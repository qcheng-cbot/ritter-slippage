import Impact.Cone.Packed

/-! Input syntax for decimal arrays.  This term elaborator emits literals
only.  All arithmetic relations on the emitted data, including both
packed words, are checked separately by the kernel. -/
open Lean Elab Term
namespace Impact.Cone

structure Row where
  vec : List ℕ
  tot : ℕ
  fwd : ℕ
  rev : ℕ

def Row.correct (r : Row) (n : ℕ) : Bool :=
  (r.vec.length == n) && (r.vec.sum == r.tot) && decide (r.tot ≤ 2^71) &&
  (r.fwd == word radix r.vec) && (r.rev == word radix r.vec.reverse)

theorem Row.middle {n : ℕ} {a b : Row} (ha : a.correct n = true) (hb : b.correct n = true) :
    lookup n a.fwd b.rev = Gap.Panels.dot a.vec b.vec := by
  simp only [Row.correct,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha hb
  rw [ha.1.2,hb.2]
  exact lookup_correct n _ _ ha.1.1.1.1 hb.1.1.1.1
    (ha.1.1.1.2.trans_le ha.1.1.2) (hb.1.1.1.2.trans_le hb.1.1.2)

elab "rowDigits% " s:str : term => do
  let xs ← (s.getString.splitOn ",").mapM (fun x => do
    let some k := x.toNat? | throwError "Expected a comma-separated list of natural numbers"
    pure k)
  let pack := fun (l : List Nat) => l.foldl (fun n x => (n <<< 144) + x) 0
  let cons := mkApp (mkConst ``List.cons [Level.zero]) (mkConst ``Nat)
  let nil := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
  let xv := xs.foldr (fun x l => mkApp2 cons (mkRawNatLit x) l) nil
  return mkApp4 (mkConst ``Row.mk) xv (mkRawNatLit xs.sum)
    (mkRawNatLit (pack xs.reverse)) (mkRawNatLit (pack xs))

elab "chunks% " s:str : term => do
  let xs ← (s.getString.splitOn ",").mapM (fun x => do
    let some k := x.toNat? | throwError "Expected a comma-separated list of natural numbers"
    pure k)
  return mkRawNatLit (xs.foldr (fun x n => (n <<< 32) + x) 0)

end Impact.Cone
