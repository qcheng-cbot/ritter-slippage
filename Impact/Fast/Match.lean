import Impact.Fast.Fees
/-! Exact interpretation of a correctly guessed pair of counts.
The final price of every survivor will use its actual, recomputed counts. -/
noncomputable section
namespace Impact.Fast
open Numeric Net

variable {n k M : ℕ}

def Fits (g : Pair M) (u : Word n (Letter M)) : Prop :=
  count (encode u).1 = g.1.val ∧ count (encode u).2 = g.2.val

theorem fits_label {g : Pair M} {u v : Word n (Letter M)}
    (h : label u = label v) (hv : Fits g v) : Fits g u := by
  have he (w : Word n (Letter M)) :
      ((label w).2.1.val,(label w).2.2.val) =
        (count (encode w).1,count (encode w).2) := by
    simp only [label,stats,encode,count,tally_full]
  have hh := (he u).symm.trans ((congrArg (fun t : Tag n M => (t.2.1.val,t.2.2.val)) h).trans (he v))
  exact ⟨(congrArg Prod.fst hh).trans hv.1,(congrArg Prod.snd hh).trans hv.2⟩

theorem valid_label {u v : Word n (Letter M)}
    (h : label u = label v) (hv : Valid (encode v)) : Valid (encode u) :=
  (label_valid u).1 ((congrArg Prod.fst h).trans ((label_valid v).2 hv))

namespace Fees

def fields (a : SideCode n M) (i : Fin n) : Pair M := (a.1 i,a.2 i)

theorem count_q (a : SideCode n M) {r : Digit M} (h : count a = r.val) :
    share r = ∑ i, qc a i := by
  simp only [share,← h,count,qc,Nat.cast_sum,Finset.sum_mul]

theorem count_real (a : SideCode n M) {r : Digit M} (h : count a = r.val) :
    total a = (share r:ℝ) := by
  rw [count_q _ h]
  simp only [total,quota,Rat.cast_sum,qc,Rat.cast_mul,qt_eq,Rat.cast_natCast]

theorem volume_eq (a b : SideCode n M) (i : Fin n) {r : Digit M} (h : count b = r.val) :
    volume (fields a i) r = qp a b i := by
  rw [volume,count_q _ h]
  rfl

theorem side_eq (a b : SideCode n M) (i : Fin n) {r : Digit M} (h : count b = r.val) :
    root (fields a i) r = (side a b i).q := by
  rw [root,volume_eq _ _ _ h,qp_eq,show duration (fields a i) = qtme a i from rfl,time_eq,
    show (side a a i).d = (side a b i).d from rfl,← Side.q_sq,Real.sqrt_sq (Side.qn _)]

theorem energy_eq (a b : SideCode n M) (i : Fin n) {r : Digit M} (h : count b = r.val) :
    energy (fields a i) r = qe a b i := by
  rw [energy,volume_eq _ _ _ h]
  rfl

variable {g : Pair M} {u : State k M} (h : Fits g u) (hu : Valid (encode u))

theorem exactE (h : Fits g u) (hu : Valid (encode u)) :
    (program k g).A u = (equal (N k) (N_pos k)).A (book (encode u) hu) := by
  rw [← qA_eq, qA,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((1/(N k:ℚ)) * (energy (fields (encode u).1 i) g.2 +
    energy (fields (encode u).2 i) g.1):ℚ):ℝ) = _
  rw [energy_eq _ _ _ h.2,energy_eq _ _ _ h.1]

theorem exactJ (h : Fits g u) (hu : Valid (encode u)) :
    (spec k g).J u = (equal (N k) (N_pos k)).J (book (encode u) hu) := by
  have hx : (program k g).X u = fun i => (book (encode u) hu i).x := by
    ext i
    change (((volume (fields (encode u).1 i) g.2-volume (fields (encode u).2 i) g.1:ℚ):ℝ)) = _
    rw [volume_eq _ _ _ h.2,volume_eq _ _ _ h.1,Rat.cast_sub,qp_eq,qp_eq]
    rfl
  have hz : (spec k g).Z u = fun i => (book (encode u) hu i).z := by
    ext i
    change root (fields (encode u).1 i) g.2 - root (fields (encode u).2 i) g.1 = _
    rw [side_eq _ _ _ h.2,side_eq _ _ _ h.1]
    rfl
  rw [Channel.Spec.J,hx,hz]
  rfl

theorem exactB (h : Fits g u) (hu : Valid (encode u)) :
    (equal (N k) (N_pos k)).B (book (encode u) hu) =
      1/(N k:ℝ) * ((share g.1:ℝ)*share g.2 + (share g.2:ℝ)*share g.1) := by
  simp only [Tiles.B,length_equal,← Finset.mul_sum,Mix.b,book,side_p,Finset.sum_add_distrib,
    ← Finset.sum_mul]
  simp only [← count_real _ h.1,← count_real _ h.2,total]

end Fees

end Impact.Fast
