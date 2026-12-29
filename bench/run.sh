#!/usr/bin/env bash
# Runs the benchmarks on every target, one at a time so that they do not disturb each other.
# TypeScript is left out: its output is the JavaScript one plus types, and tsx wraps every function to keep its
# name, which made the reference implementation five times slower.
# Usage: bench/run.sh [dotnet|js|py|beam]...
set -euo pipefail

cd "$(dirname "$0")/Sectio.Bench"

targets=("$@")
if [ ${#targets[@]} -eq 0 ]; then
  targets=(dotnet js py beam)
fi

fable() { # <language> <output directory>
  dotnet fable --noRestore --lang "$1" -o "$2"
}

build_target() {
  case "$1" in
    dotnet) dotnet build --no-restore -c Release ;;
    js) fable javascript build/js ;;
    py) fable python build/py && uv sync --frozen ;;
    beam) fable beam build/beam && (cd build/beam && rebar3 compile) ;;
    *) echo "Unknown target: $1" >&2; return 2 ;;
  esac
}

run_target() {
  case "$1" in
    dotnet) dotnet run --no-build -c Release ;;
    js) node --expose-gc build/js/Main.js ;;
    py) uv run --frozen python build/py/main.py ;;
    beam)
      # +Bd: stop on Ctrl-C instead of opening a menu.
      ERL_LIBS="$PWD/build/beam/_build/default/lib" erl +Bd -noshell -eval 'main:main([])' -s init stop
      ;;
  esac
}

mkdir -p build

# dotnet reports errors on standard output, so show it if restoring fails.
if ! { dotnet tool restore && dotnet restore; } >build/restore.log 2>&1; then
  cat build/restore.log >&2
  echo "Restoring packages failed" >&2
  exit 1
fi

# Build everything first, in parallel, so that nothing else is running while measuring.
declare -A builds=() # target -> pid

# Background jobs of a script ignore Ctrl-C, so stop them here. `set -m` gives each build a process group
# of its own, which also contains the processes that it starts.
stop_builds() {
  trap - INT TERM
  echo "Interrupted, stopping: ${!builds[*]}" >&2
  for pid in "${builds[@]}"; do
    kill -KILL -- "-$pid" 2>/dev/null || true
  done
  exit 130
}
trap stop_builds INT TERM

echo "Building: ${targets[*]}" >&2
set -m
for target in "${targets[@]}"; do
  build_target "$target" >"build/$target.log" 2>&1 </dev/null &
  builds[$target]=$!
done
set +m

failed=()
for target in "${!builds[@]}"; do
  if ! wait "${builds[$target]}"; then
    cat "build/$target.log" >&2
    failed+=("$target")
  fi
done
if [ ${#failed[@]} -ne 0 ]; then
  echo "Not built: ${failed[*]}" >&2
  exit 1
fi

trap - INT TERM

dotnet build-server shutdown >/dev/null 2>&1 || true

for target in "${targets[@]}"; do
  run_target "$target"
done
