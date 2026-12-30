#!/usr/bin/env bash
# Builds the proofs, replays them in the kernel, and allows only the standard axioms:
# `propext`, `Classical.choice` and `Quot.sound`.
#
# A plain `lake check` also replays all of `Init` and `Std`, which takes almost all of its time.
# This checks only the constants of this project and the parts of the standard library they depend on.
set -euo pipefail
cd "$(dirname "$0")"

# Lean only warns about `sorry`, so turn warnings into failures.
lake build --wfail

# List the modules from the files, so that one missing from Sectio.lean is still checked.
# A file that the build does not cover makes the export fail.
files="$(find . -name '*.lean' -not -path './.lake/*' -not -path ./Export.lean | sort)"
mapfile -t modules < <(sed 's|^\./||; s|\.lean$||; s|/|.|g' <<<"$files")

export_file="$(mktemp)"
trap 'rm -f "$export_file"' EXIT
# Without this, Lean would carry on after a panic and could leave constants out.
LEAN_ABORT_ON_PANIC=1 lake env lean --run Export.lean "${modules[@]}" >"$export_file"
lake check --from-export="$export_file"
