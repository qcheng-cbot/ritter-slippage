#!/usr/bin/env bash
# From the project root after lake exe cache get.
# Staging limits parallel work on large proof terms.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
# Separate invocations prevent multiple enlarged proof targets from
# being launched together. A single target can still build dependencies.
staged_build() {
    local part
    for part in "$@"; do
        lake build "$part"
    done
}
staged_build +Impact.Gap.Gram +Impact.Fast.Summary +Impact.Continuity
staged_build +Impact.Gap.WitnessData +Impact.Rank.Margin
for (( i=0; i<18; i+=2 )); do
    staged_build "+Impact.Gap.WitnessPart$i" "+Impact.Gap.WitnessPart$((i+1))"
done
staged_build +Impact.Gap.WitnessPart18
staged_build +Impact.Gap.Result +Impact.Gap.Witness +Impact.Witness
staged_build +Impact.Sheets.TilePlan +Impact.Rank.Global
for c in 0 a b c d e f h i j k l m n o; do
    p="+Impact.Sheets.C$c"
    staged_build "$p.Sites"
    staged_build "$p.Factors" "$p.Axes"
    for (( i=0; i<12; i+=2 )); do
        staged_build "$p.Test$i" "$p.Test$((i+1))"
    done
    staged_build "$p.Test12"
    for (( i=0; i<10; i+=2 )); do
        staged_build "$p.Panel$i" "$p.Panel$((i+1))"
    done
    staged_build "$p.Matrix" "$p.Views"
done
staged_build +Impact.Sheets.C0.BetaCheck
staged_build +Impact.Sheets.C0.Pledge
for (( i=0; i<8; i++ )); do
    staged_build "+Impact.Sheets.C0.Cap$i"
done
staged_build +Impact.Sheets.C0.Bound
for c in 0 a b c d e f h i j k l m n o; do
    staged_build "+Impact.Sheets.C$c.Proof"
done
for (( i=0; i<132; i+=2 )); do
    args=()
    for j in "$i" "$((i+1))"; do
        matches=(Impact/Sheets/C?/Ray${j}V0.lean)
        test "${#matches[@]}" = 1 && test -f "${matches[0]}" || exit 1
        path="${matches[0]%.lean}"
        args+=("+${path//\//.}")
    done
    staged_build "${args[@]}"
done
staged_build +Impact.Sheets.Co.Ray132V0
for (( i=0; i<34; i++ )); do
    staged_build "+Impact.Sheets.Range$i"
done
staged_build +Impact.Sheets.Control +Impact.Sheets.Result
staged_build +Impact.Rate.Consequence +Impact.Fine.Table
for (( i=0; i<16; i+=2 )); do
    staged_build "+Impact.Fine.Part$i" "+Impact.Fine.Part$((i+1))"
done
staged_build +Impact.Fine.Direct
for i in $(seq -w 0 31); do
    staged_build "+Impact.Lag.Part$i"
done
staged_build +Impact.Lag.Edge
staged_build +Impact.Weave.Detail +Impact.Floor.Series
staged_build +Impact.Horizon.Lattice
staged_build +Impact.Horizon.Examples +Impact.Horizon.Classifier
lake build
lake env lean checks/LatticeAudit.lean
lake env lean checks/ScaleTest.lean
lake env lean checks/Parity.lean
lake env lean checks/ScaleAudit.lean
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean
lake env lean checks/Usage.lean
lake env lean checks/Evaluate.lean
lake env python3 checks/replay.py
