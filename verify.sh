#!/bin/sh
# Run inside the pinned Lake environment. The argument, if given, is the
# prebuilt Mathlib checkout, used to verify the exact dependency revision.
set -eu
cd "$(dirname "$0")"
mathlib=${1:-.lake/packages/mathlib}
revision=$(git -C "$mathlib" rev-parse HEAD)
test "$revision" = 56a005855ea17e0b0958f73ec801ae140b0a1679
version=$(lean --version)
case "$version" in
  *"version 4.35.0,"*) ;;
  *) echo "Wrong Lean toolchain" >&2; exit 1 ;;
esac
printf '%s\nMathlib %s\n' "$version" "$revision"
src=submission/Solution.lean
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|run_tac|sorryAx)([^[:alnum:]_]|$)' "$src"; then
  echo "Source audit failed" >&2
  exit 1
fi
printf '%s\n' 'lean -j2 -DwarningAsError=true submission/Solution.lean'
out=$(lean -j2 -DwarningAsError=true "$src") || { printf '%s\n' "$out"; exit 1; }
printf '%s\n' "$out"
for n in common_reading exact_test two_weights exact_maximum square_exact finite_sharp transfer_coordinate energy_of_coordinate power_sharp quadratic_example cubic_example endpoint_rigidity exact_nonattainment; do
  printf '%s\n' "$out" | grep -Fxq "'YME5.$n' depends on axioms: [propext, Classical.choice, Quot.sound]"
done
test "$(printf '%s\n' "$out" | wc -l)" -eq 13
printf '%s\n' 'PASS. Lean accepted the file. All 13 axiom reports matched.'
