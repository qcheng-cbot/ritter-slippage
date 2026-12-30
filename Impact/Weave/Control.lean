import Impact.Weave.Refine
/-! Iterating the coupling gives simultaneous control of the error and the cell differences. -/
noncomputable section
namespace Impact.Weave
open Mesh Phase Relax
variable {n : ℕ} {h : ℝ} {m : ℝ → Mix} {U : ℕ → ℝ}

theorem Rates.iterate (hu : Rates m U) (hm : Best m) (hn : Step n h) (k : ℕ) :
    err m h - cap U n h ≤
      2^k*(err m (h/2^k)-cap U (2^k*n) (h/2^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := hu.single hm (hn.subdivide k)
    rw [pow_succ,pow_succ' (2:ℕ),mul_assoc (2:ℕ),←div_div]
    exact ih.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hh (by positivity))

theorem Rates.crude (hu : Rates m U) (hm : Best m) (hn : Step n h) :
    err m h - cap U n h ≤ 99000000000000 * rad h ^ 2 := by
  have he := mul_nonneg (mul_nonneg hn.pos.le (rad_nn h)) (zero_le_one.trans (hu.large hn.nat))
  unfold cap
  linarith only [he,(err_est hm hn).2]

theorem Rates.error (hu : Rates m U) (hm : Best m) (hn : Step n h) :
    err m h ≤ cap U n h := by
  by_contra! hbad
  have hp := sub_pos.mpr hbad
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (99000000000000 * rad h ^ 2/(err m h-cap U n h))
    (by norm_num : (1:ℝ) < 16)
  rw [div_lt_iff₀ hp] at hk
  have he := (hu.iterate hm hn (k*8)).trans (mul_le_mul_of_nonneg_left
    (hu.crude hm (hn.subdivide (k*8))) (by positivity))
  rw [pow_mul,rad_div h (by positivity : 0 < (2:ℝ)^k)] at he
  rw [show (16:ℝ)^k = ((2:ℝ)^k)^4 by rw [←pow_mul,mul_comm,pow_mul];norm_num] at hk
  have hq : 0 < (2:ℝ)^k := by positivity
  field_simp at he
  linarith only [he,hk]

theorem Rates.variation (hu : Rates m U) (hm : Best m) (hn : Step n h) :
    Weave.variation m (2*n) (h/2) ≤ 2*10^19 * U (2*n) := by
  have hg := combined hm hn (hu.ctl hn.half)
  have he := hu.error hm hn.half
  have hp := mul_pos hn.half.pos (rad_pos hn.half.pos)
  unfold cap at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,hg,(err_est hm hn).1,mul_nonneg hp.le (zero_le_one.trans (hu.large hn.half.nat))]

def initial (n : ℕ) := 3600*n*rad (1/n)

theorem initial_rates (hm : Best m) : Rates m initial := by
  constructor
  · intro n h hn
    rw [initial,hn.width]
    exact basic_gauge hm hn
  · intro n hn
    have he := (rad_half (Step.of_nat hn).pos).2
    unfold initial
    push_cast
    rw [mul_comm (2:ℝ) (n:ℝ),←div_div]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]

end Impact.Weave
