import Impact.Bins.Duration
/-! No prescribed finite sign word can be absent near the critical
quotient. This continues to hold after deleting any null set. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

variable {v : ℝ → ℝ} {A B e p k ε η : ℝ} {C : Cell} {N : ℕ}

def Patterns (v : ℝ → ℝ) (N : ℕ) :=
  ∀ S : Set ℝ, (∀ᵐ t ∂μ, t ∈ S) → ∀ f : Fin N → Bool,
    ∃ t : Fin N → ℝ, StrictMono t ∧ ∀ i, t i ∈ Ioo (0:ℝ) 1 ∧ t i ∈ S ∧
      if f i then 0 < v (t i) else v (t i) < 0

theorem visit (hc : C.dom ⊆ unit.dom) {S : Set ℝ} (hs : ∀ᵐ t ∂μ, t ∈ S)
    (ht : 0 < time C v A e) : ∃ t ∈ C.dom, t ∈ Ioo (0:ℝ) 1 ∧ t ∈ S ∧ band A e (v t) := by
  by_contra! hh
  have he : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  apply ht.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae ((ae_restrict_iff' unit.meas).mp hs),
    ae_restrict_mem C.meas] with t h0 h1 h2
  have hu := hc h2
  have hh' := hh t h2 ⟨hu.1,lt_of_le_of_ne hu.2 h0⟩ (h1 hu)
  simp only [mark,if_neg hh',Pi.zero_apply]

theorem Site.patterns (h : Site v k N ε η) : Patterns v N := by
  obtain ⟨l,d,hd,a,b,e,p,h1,h2,_,_,_,_,_,_,hh,ht⟩ := h
  intro S hs f
  have ha (i : Fin N) : ∃ t ∈ (bin l d hd i).dom, t ∈ Ioo (0:ℝ) 1 ∧ t ∈ S ∧
      if f i then 0 < v t else v t < 0 := by
    have hx := bin_inside h1 h2 hd i
    have hp := (bin l d hd i).pos
    cases f i
    · obtain ⟨t,hm,hu,hg,hb⟩ := visit hx hs ((mul_pos hp hh.other).trans (ht i).2)
      exact ⟨t,hm,hu,hg,neg_pos.mp hb.1⟩
    obtain ⟨t,hm,hu,hg,hb⟩ := visit hx hs ((mul_pos hp hh.freq).trans (ht i).1)
    exact ⟨t,hm,hu,hg,hb.1⟩
  choose t hx ht' using ha
  refine ⟨t,?_,ht'⟩
  intro i j hij
  have hi : (i.val+1:ℝ) ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hij)
  exact lt_of_le_of_lt ((hx i).2.trans (add_le_add_left (mul_le_mul_of_nonneg_right hi hd.le) l))
    (hx j).1

theorem ratio (hs : tiltBand A B e p) (hk : 0 < k) {x y : ℝ}
    (hx : band (k*A) e x) (hy : band (k*B) e y) : 16*x < y := by
  have hx' := (abs_lt.mp hx.2).2
  have hy' := (abs_lt.mp hy.2).1
  linarith only [hx',hy',mul_lt_mul_of_pos_left hs.2 hk]

theorem Together.directions (h : Together C v k A B e p)
    (hs : tiltBand A B e p) (hk : 0 < k) :
    C.len*(16/17) < time C v (k*A) e ∧
    ∀ x y, band (k*A) e x → band (k*B) e y → 16*x < y :=
  ⟨(mul_lt_mul_of_pos_left hs.1 C.pos).trans h.1,fun _ _ => ratio hs hk⟩

end Impact.Bins

