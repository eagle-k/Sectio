#!/usr/bin/env bash
# Runs the test suite on every target, in parallel.
# Usage: tests/run.sh [dotnet|js|ts|py|beam]...
set -euo pipefail

cd "$(dirname "$0")/Sectio.Tests"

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
      fable beam build/beam &&
        (cd build/beam && rebar3 compile &&
          ERL_LIBS="$PWD/_build/default/lib" erl -noshell -eval 'main:main([])' -s init stop)
      ;;
    *) echo "Unknown target: $1" >&2; return 2 ;;
  esac
}

# Restore once up front: concurrent restores would race on obj/.
dotnet tool restore >/dev/null
dotnet restore

mkdir -p build
pids=()
for target in "${targets[@]}"; do
  run_target "$target" >"build/$target.log" 2>&1 &
  pids+=("$!")
done

failed=()
for i in "${!targets[@]}"; do
  status=0
  wait "${pids[$i]}" || status=$?
  echo "=== ${targets[$i]} (exit $status)"
  cat "build/${targets[$i]}.log"
  if [ "$status" -ne 0 ]; then failed+=("${targets[$i]}"); fi
done

if [ ${#failed[@]} -ne 0 ]; then
  echo "FAILED: ${failed[*]}" >&2
  exit 1
fi
echo "All targets passed: ${targets[*]}"
