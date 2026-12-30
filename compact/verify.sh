#!/usr/bin/env bash
# Run from the extracted project after populating the pinned mathlib cache.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
if [ "${1:-}" = "--core" ]; then
    lake build +Slippage.Exact
else
    [ "$#" -eq 0 ] || { echo 'Usage: bash verify.sh [--core]' >&2;exit 2; }
    lake build
    lake env lean -s 65536 --run Replay.lean
    python3 -B check.py
fi
