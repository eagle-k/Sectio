#!/usr/bin/env bash
# Runs the test suite on every target, in parallel.
# Usage: [TEST_TIMEOUT=seconds] tests/run.sh [dotnet|js|ts|py|beam]...
set -euo pipefail

cd "$(dirname "$0")/Sectio.Tests"

# Quill cannot interrupt a synchronous test that never returns, so each target
# (compilation included) is killed from the outside after this many seconds.
limit="${TEST_TIMEOUT:-120}"

targets=("$@")
if [ ${#targets[@]} -eq 0 ]; then
  targets=(dotnet js ts py beam)
fi

fable() { # <language> <output directory>
  dotnet fable --noRestore --lang "$1" -o "$2"
}

run_target() {
  case "$1" in
    dotnet) dotnet run --no-restore ;;
    js) fable javascript build/js && node build/js/Main.js ;;
    ts) fable typescript build/ts && tsx build/ts/Main.ts ;;
    py) fable python build/py && uv run --frozen python build/py/main.py ;;
    beam)
      # Hedgehog does not compile on BEAM (see Main.fs), so drop its generated Erlang code.
      fable beam build/beam &&
        rm -rf build/beam/fable_modules/{Hedgehog,Scriptorium.Hedgehog}.*/src &&
        (cd build/beam && rebar3 compile &&
          ERL_LIBS="$PWD/_build/default/lib" erl -noshell -eval 'main:main([])' -s init stop)
      ;;
    *) echo "Unknown target: $1" >&2; return 2 ;;
  esac
}
export -f fable run_target

# Restore once up front: concurrent restores would race on obj/.
dotnet tool restore >/dev/null
dotnet restore

mkdir -p build
declare -A running=() # pid -> target

# `timeout` leads a process group per target, which Ctrl-C does not reach. The whole
# group is killed with SIGKILL because a busy Erlang VM ignores SIGTERM.
stop_all() {
  trap - INT TERM
  if [ ${#running[@]} -ne 0 ]; then
    echo "Interrupted, stopping: ${running[*]}" >&2
    for pid in "${!running[@]}"; do
      kill -KILL -- "-$pid" 2>/dev/null || true
    done
    wait || true
  fi
  exit 130
}
trap stop_all INT TERM

echo "Running (limit ${limit}s each): ${targets[*]}"
for target in "${targets[@]}"; do
  timeout --signal=KILL "$limit" bash -c 'run_target "$1"' _ "$target" \
    >"build/$target.log" 2>&1 </dev/null &
  running[$!]="$target"
done

# Report each target as soon as it finishes. Poll instead of using `wait -n`:
# bash 5.2's `wait -n` can miss children that ended together.
failed=()
while [ ${#running[@]} -ne 0 ]; do
  for pid in "${!running[@]}"; do
    if kill -0 "$pid" 2>/dev/null; then continue; fi
    status=0
    wait "$pid" || status=$?
    target="${running[$pid]}"
    unset "running[$pid]"

    echo "=== $target (exit $status)"
    cat "build/$target.log"
    # 137: killed by SIGKILL, i.e. the limit was reached
    if [ "$status" -eq 137 ]; then
      echo
      echo "TIMEOUT: $target did not finish within ${limit}s (a test may never return)" >&2
      failed+=("$target(timeout)")
    elif [ "$status" -ne 0 ]; then
      failed+=("$target")
    fi
    if [ ${#running[@]} -ne 0 ]; then echo "--- still running: ${running[*]}"; fi
  done
  if [ ${#running[@]} -ne 0 ]; then sleep 0.2; fi
done

if [ ${#failed[@]} -ne 0 ]; then
  echo "FAILED: ${failed[*]}" >&2
  exit 1
fi
echo "All targets passed: ${targets[*]}"
