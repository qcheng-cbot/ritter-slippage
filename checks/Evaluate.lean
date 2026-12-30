import Impact.Fast.Accuracy
import Impact.Fast.Count

/-! Small execution tests only. All precision claims follow from theorems.
No compiled evaluation in this file is used as a proof. -/
open Impact

#eval show IO Unit from do
  let a := Series.term 0
  let b := Numeric.algorithm 2 1 10000
  let c := Numeric.algorithm 2 2 10000
  IO.println s!"Series.term 0 = {a}"
  IO.println s!"Numeric.algorithm 2 1 10000 = {b}"
  IO.println s!"Numeric.algorithm 2 2 10000 = {c}"
  unless a == 0 do throw <| IO.userError "Nonzero first term"
  unless b == 12833367782183832037 / (1478320312500000000000:ℚ) do
    throw <| IO.userError "Two-cell test with M = 1"
  unless c == 9439567616033 / (748671875000000:ℚ) do
    throw <| IO.userError "Two-cell test with M = 2"

/- In a one-cell test with M=1 the validity bit and the charge distinguish
   some letters with the same counts. A nontrivial pruning step remains. -/
#eval show IO Unit from do
  let a := Fast.estimate 0
  let b := (Fast.stage 0 ((1,1) : Fast.Pair 1) 1).length
  let c := Fast.search 0 1 100
  let d := Fast.search 1 0 100
  IO.println s!"Fast.estimate 0 = {a}"
  IO.println s!"One cell with totals (1,1) and M=1 keeps {b} of 16 letters."
  IO.println s!"One cell with M=1 and sixteen cells with M=0 have scores {c}, {d}."
  unless a == 0 && b == 12 && c == 0 && d == 0 do
    throw <| IO.userError "Pruned search check"
