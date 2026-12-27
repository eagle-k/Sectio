#!/usr/bin/env bash
# Runs the test suite on every target, in parallel.
# Usage: [BUILD_TIMEOUT=seconds] [TEST_TIMEOUT=seconds] tests/run.sh [dotnet|js|ts|py|beam]...
set -euo pipefail

cd "$(dirname "$0")/Sectio.Tests"

# Building and testing are limited separately, both from the outside, in seconds per target.
# The first build after a clone also compiles every package with Fable, which can take minutes on slow machines.
build_limit="${BUILD_TIMEOUT:-600}"
# Quill cannot interrupt a synchronous test that never returns.
test_limit="${TEST_TIMEOUT:-120}"

targets=("$@")
if [ ${#targets[@]} -eq 0 ]; then
  targets=(dotnet js ts py beam)
fi

fable() { # <language> <output directory>
  dotnet fable --noRestore --lang "$1" -o "$2"
}

build_target() {
  case "$1" in
    dotnet) dotnet build --no-restore ;;
    js) fable javascript build/js ;;
    ts) fable typescript build/ts ;;
    py) fable python build/py && uv sync --frozen ;;
    beam)
      # Hedgehog does not compile on BEAM (see Main.fs), so drop its generated Erlang code.
      fable beam build/beam &&
        rm -rf build/beam/fable_modules/{Hedgehog,Scriptorium.Hedgehog}.*/src &&
        cd build/beam && rebar3 compile
      ;;
    *) echo "Unknown target: $1" >&2; return 2 ;;
  esac
}

test_target() {
  case "$1" in
    dotnet) dotnet run --no-build ;;
    js) node build/js/Main.js ;;
    ts) tsx build/ts/Main.ts ;;
    py) uv run --frozen python build/py/main.py ;;
    beam)
      cd build/beam &&
        ERL_LIBS="$PWD/_build/default/lib" erl -noshell -eval 'main:main([])' -s init stop
      ;;
  esac
}
export -f fable build_target test_target

# Restore once up front: concurrent restores would race on obj/.
dotnet tool restore >/dev/null
dotnet restore

mkdir -p build
declare -A running=() # pid -> target
declare -A stage=()   # target -> build or test

# Starts a stage of a target in the background, appending to the target's log.
start() { # <build|test> <target>
  local limit="$build_limit"
  if [ "$1" = test ]; then limit="$test_limit"; fi
  timeout --signal=KILL "$limit" bash -c '"$1_target" "$2"' _ "$1" "$2" \
    >>"build/$2.log" 2>&1 </dev/null &
  running[$!]="$2"
  stage[$2]="$1"
}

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

echo "Running (limits: build ${build_limit}s, test ${test_limit}s each): ${targets[*]}"
for target in "${targets[@]}"; do
  : >"build/$target.log"
  start build "$target"
done

# Test each target once it is built, and report it as soon as it finishes. Poll instead of using `wait -n`:
# bash 5.2's `wait -n` can miss children that ended together.
failed=()
while [ ${#running[@]} -ne 0 ]; do
  for pid in "${!running[@]}"; do
    if kill -0 "$pid" 2>/dev/null; then continue; fi
    status=0
    wait "$pid" || status=$?
    target="${running[$pid]}"
    unset "running[$pid]"

    if [ "${stage[$target]}" = build ] && [ "$status" -eq 0 ]; then
      start test "$target"
      continue
    fi

    echo "=== $target (${stage[$target]}, exit $status)"
    cat "build/$target.log"
    # 137: killed by SIGKILL, i.e. the limit was reached
    if [ "$status" -eq 137 ]; then
      echo
      if [ "${stage[$target]}" = build ]; then
        echo "TIMEOUT: $target was not built within ${build_limit}s (raise BUILD_TIMEOUT?)" >&2
      else
        echo "TIMEOUT: $target did not finish testing within ${test_limit}s (a test may never return)" >&2
      fi
      failed+=("$target(${stage[$target]} timeout)")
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
