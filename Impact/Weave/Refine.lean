import Impact.Weave.Coupling
/-! Recover the full power of the width in the clipping estimate.
Split scales while retaining a penalty on the variation of the moments. -/
noncomputable section
namespace Impact.Weave
open Mesh Phase Relax
variable {n : ℕ} {h M a : ℝ} {m : ℝ → Mix}

def err (m : ℝ → Mix) (h : ℝ) :=
  project (X m) (Z m) h 0 - I m

def variation (m : ℝ → Mix) (n : ℕ) (h : ℝ) :=
  volumePower n (sample (X m) h 0) (sample (Z m) h 0) 1

theorem variation_nn (m : ℝ → Mix) (n : ℕ) (h : ℝ) :
    0 ≤ variation m n h := volume_nn _ _ _ _

theorem err_est (hm : Best m) (hn : Step n h) :
    0 ≤ err m h ∧ err m h ≤ 99000000000000 * rad h ^ 2 := by
  rw [err,hm.profile.exact hn]
  exact hm.accurate hn

theorem edge (hm : Best m) (hn : Step n h) (ha : 0 < a) (hb : a < h) :
    I m - project (X m) (Z m) h a ≤ 80000000*h*rad h := by
  let p := trim hn ha hb
  have hg := (shrink hn ha hb).mat (conserve hm.profile.left hn ha hb)
    (conserve hm.profile.right hn ha hb) hn.pos
  rw [←identify _ _ _ (wide_eq hn a) (wide_packed (X m) hn ha.le hb.le)
    (wide_packed (Z m) hn ha.le hb.le)] at hg
  change |project (X m) (Z m) h a-record p (X m) (Z m)| ≤ _ at hg
  linarith only [(abs_le.mp hg).1,hm.below p]

theorem rad_half (_hh : 0 < h) :
    rad h ≤ 2*rad (h/2) ∧ 8/5 * rad (h/2) ≤ rad h := by
  have ha : rad h = rad 2 * rad (h/2) := by
    rw [←rad_mul,mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))]
  have h1 : 8/5 ≤ rad 2 := by have e := rho_bounds.1;unfold ρ at e;linarith
  have h2 : rad 2 ≤ 2 := by have e := rho_bounds.2;unfold ρ at e;linarith
  rw [ha]
  exact ⟨mul_le_mul_of_nonneg_right h2 (rad_nn _),mul_le_mul_of_nonneg_right h1 (rad_nn _)⟩

theorem combined (hm : Best m) (hn : Step n h) (hc : Controls m (h/2) M) :
    5200*(err m h - 2*err m (h/2)) + (h/2)*rad (h/2)*variation m (2*n) (h/2) ≤
      10^18*((h/2)*rad (h/2))*M := by
  obtain ⟨b,hb⟩ := hc
  have hg := (hb.tension hm hn.half).merge
  have he (f : ℝ → ℝ) (k : ℤ) :
      pair (sample f (h/2) 0) k = sample f h (0-k*(h/2)) := by
    rw [←sample_pair,mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))]
  rw [he,he,he,he,mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))] at hg
  simp only [Int.cast_zero,Int.cast_neg,Int.cast_one,zero_mul,sub_zero,neg_mul,one_mul,
    sub_neg_eq_add,zero_add] at hg
  have hh := edge hm hn (half_pos hn.pos) (half_lt_self hn.pos)
  have hi := mul_le_mul_of_nonneg_left (rad_half hn.pos).1 hn.pos.le
  have hj := mul_le_mul_of_nonneg_left hb.large (mul_nonneg hn.half.pos.le (rad_nn (h/2)))
  unfold err project variation
  unfold project at hh
  unfold scale at hg
  linarith only [hg,hh,hi,hj,mul_nonneg hn.pos.le (rad_nn (h/2))]

structure Rates (m : ℝ → Mix) (U : ℕ → ℝ) : Prop where
  ctl : ∀ {n h}, Step n h → Controls m h (U n)
  grow : ∀ {n : ℕ}, 1 ≤ n → U (2*n) ≤ 5/4*U n

variable {U : ℕ → ℝ}

theorem Rates.large (hu : Rates m U) (hn : 1 ≤ n) : 1 ≤ U n := by
  obtain ⟨_,hb⟩ := hu.ctl (Step.of_nat hn)
  exact hb.large

def cap (U : ℕ → ℝ) (n : ℕ) (h : ℝ) := 10^15*(h*rad h)*U n

theorem Rates.single (hu : Rates m U) (hm : Best m) (hn : Step n h) :
    err m h - cap U n h ≤ 2*(err m (h/2)-cap U (2*n) (h/2)) := by
  have he := combined hm hn (hu.ctl hn.half)
  have hg := mul_le_mul_of_nonneg_left (hu.grow hn.nat) (mul_nonneg hn.half.pos.le (rad_nn (h/2)))
  have hp := zero_le_one.trans (hu.large hn.nat)
  have hh := mul_le_mul_of_nonneg_left (rad_half hn.pos).2 (mul_nonneg hn.pos.le hp)
  unfold cap
  linarith only [he,hg,hh,mul_nonneg (mul_nonneg hn.half.pos.le (rad_nn (h/2)))
    (variation_nn m (2*n) (h/2)), mul_nonneg (mul_nonneg hn.pos.le hp) (rad_nn (h/2))]

end Impact.Weave
