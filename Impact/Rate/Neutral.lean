import Impact.Rate.Stable
/-! A correction by a multiple of the absolute rate enforces balance
exactly. It preserves both signs and tends to zero in the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax
open Strict FiniteRate

def imbalance (v : ℝ → ℝ) := unit.mass v / Strict.size v
def neutral (v : ℝ → ℝ) (t : ℝ) := v t - imbalance v * |v t|

variable {M : ℕ} {v w : ℝ → ℝ} {x : ℕ → ℝ → ℝ}

theorem imbalance_bound (v : ℝ → ℝ) : |imbalance v| ≤ 1 := by
  have hh : |unit.mass v| ≤ Strict.size v := abs_integral_le_integral_abs
  rcases (Strict.size_nn v).eq_or_lt with hv|hv
  · rw [imbalance,←hv,div_zero,abs_zero];norm_num
  rw [imbalance,abs_div,abs_of_pos hv,div_le_iff₀ hv,one_mul]
  exact hh

theorem neutral_bal (hv : Sq v) : unit.mass (neutral v) = 0 := by
  have he : unit.mass (neutral v) = unit.mass v-imbalance v*Strict.size v := by
    unfold neutral Strict.size Cell.mass
    rw [integral_sub (integr hv) ((integr hv).abs.const_mul _),integral_const_mul]
  rw [he,imbalance]
  by_cases hn : Strict.size v = 0
  · rw [hn,mul_zero,sub_zero]
    exact abs_eq_zero.mp (le_antisymm ((show |unit.mass v| ≤ Strict.size v from
      abs_integral_le_integral_abs).trans_eq hn) (abs_nonneg _))
  rw [div_mul_cancel₀ _ hn,sub_self]

theorem neutral_charge (v : ℝ → ℝ) (t : ℝ) :
    abs (imbalance v * |v t|) ≤ |v t| := by
  rw [abs_mul,abs_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (imbalance_bound _)

theorem neutral_size (v : ℝ → ℝ) (t : ℝ) : |neutral v t| ≤ 2*|v t| := by
  rw [neutral,two_mul]
  exact (abs_sub _ _).trans (add_le_add_left (neutral_charge v t) _)

theorem neutral_pos {t : ℝ} (ht : 0 ≤ v t) : 0 ≤ neutral v t :=
  sub_nonneg.mpr ((le_abs_self _).trans ((neutral_charge v t).trans_eq (abs_of_nonneg ht)))

theorem neutral_neg {t : ℝ} (ht : v t ≤ 0) : neutral v t ≤ 0 := by
  have hp := (neg_le_abs _).trans (neutral_charge v t)
  rw [abs_of_nonpos ht] at hp
  rw [neutral,abs_of_nonpos ht]
  linarith only [hp]

theorem neutral_sign (v : ℝ → ℝ) {t u : ℝ} (h : 0 ≤ v t*v u) :
    0 ≤ neutral v t*neutral v u := by
  rcases mul_nonneg_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact mul_nonneg (neutral_pos h1) (neutral_pos h2)
  exact mul_nonneg_of_nonpos_of_nonpos (neutral_neg h1) (neutral_neg h2)

theorem neutral_blocks (hv : Bins.Blocks v M) : Bins.Blocks (neutral v) M := by
  obtain ⟨S,b,hS,hm,hs⟩ := hv
  exact ⟨S,b,hS,hm,fun _ ht _ hu he => neutral_sign v (hs _ ht _ hu he)⟩

theorem neutral_cont (hv : Continuous v) : Continuous (neutral v) := by
  unfold neutral;fun_prop

theorem neutral_nice (hv : Nice v) : Nice (neutral v) := by
  obtain ⟨C,h⟩ := hv
  have ha : Nice (mag v) :=
    ⟨C,continuous_abs.measurable.comp h.meas,fun t => by rw [mag,abs_abs];exact h.bound t⟩
  exact (show Nice v from ⟨_,h⟩).sub ((Nice.const _).mul ha)

theorem Dominated.neutralized (h : Dominated v x w)
    (hb : unit.mass v = 0) (hp : 0 < Strict.size v) :
    Dominated v (fun n => neutral (x n)) (fun t => 2*w t) := by
  have ht : Tendsto (fun n => imbalance (x n)) atTop (𝓝 0) := by
    simpa only [imbalance,hb,zero_div] using h.mass.div h.size hp.ne'
  refine ⟨h.sq.const_mul _,fun n => (h.terms n).sub
    ((h.terms n).abs.const_mul (imbalance (x n))),?_,?_⟩
  · intro n t
    rw [two_mul]
    exact (neutral_size _ _).trans (by rw [two_mul];exact add_le_add (h.bound _ _) (h.bound _ _))
  filter_upwards [h.limit] with t he
  simpa only [neutral,zero_mul,sub_zero] using he.sub (ht.mul he.abs)

end Impact.Rate

