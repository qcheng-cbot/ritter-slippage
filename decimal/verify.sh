#!/usr/bin/env bash
# Supply a completed build of the main project. No changes to it are needed.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
unset MATHLIB LEAN_PATH
if [[ "$#" -ne 1 ]]; then echo 'Usage: bash verify.sh /path/to/Ritter-Full-Lean' >&2; exit 2; fi
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
base=$(cd -- "$1" && pwd -P)
cd "$base"
src=$base/.lake/build/lib/lean/Impact
for f in "$src.olean" "$src/Horizon/Answer.olean" "$base/checks/Slice.lean";do
    if [[ ! -f "$f" ]];then echo "Missing build dependency $f" >&2;exit 2;fi
done
python3 -B "$here/check.py"
export LEAN_PATH=$(lake env printenv LEAN_PATH)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/Impact"
ln -s "$src.olean" "$work/Impact.olean"
for f in "$src"/*;do
    case "${f##*/}" in Decimal.*) continue;; esac
    ln -s "$f" "$work/Impact/"
done
cp "$here/Impact/Decimal.lean" "$work/Impact/Decimal.lean"
cp "$base/lean-toolchain" "$work/"
export LEAN_PATH="$work:$LEAN_PATH"
cd "$work"
lean -o Impact/Decimal.olean Impact/Decimal.lean
lean -s 65536 --run "$base/checks/Slice.lean" Impact.Decimal
