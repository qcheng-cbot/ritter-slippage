import Impact.Weave.Loads
/-! A first, logarithmic bound for the variation of the projected prices. -/
noncomputable section
namespace Impact.Weave
open Mesh Phase Relax
variable {m : ℝ → Mix} {n : ℕ} {h : ℝ} {K : ℝ → ℝ → ℝ → ℝ}

def dy (k : ℕ) := 1/(2:ℝ)^k

theorem dy_step (k : ℕ) : Step (2^k) (dy k) := by
  simpa [dy] using Step.of_nat (by positivity : 0 < (2:ℕ)^k)

theorem dy_succ (k : ℕ) : dy (k+1) = dy k/2 := by rw [dy,dy,pow_succ,div_div]

theorem dy_nn (k : ℕ) : 0 < dy k := (dy_step k).pos

theorem first_pass (hm : Best m) (hn : Step n h) :
    load (X m) n (h/2) + load (Z m) n (h/2) ≤ 4*10^9 := by
  apply loads hm (initial_rates hm) hn (by norm_num)
  have he : root4 (h/2)*initial (2*n) = 3600 := by
    rw [initial,hn.half.width]
    linarith only [congrArg (fun v => ((2*n:ℕ):ℝ)*v) (root_mass hn.half.pos),hn.half.eq]
  linarith only [he]

def coarse (K : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  frame K f (2^k) (dy k)

def cost (k : ℕ) : ℝ := 3600 + 4*10^9 * k

theorem density_coarse (hk : PulseLaw K) {f : ℝ → ℝ} (hf : Field 1200 f)
    (hl : ∀ k : ℕ, load f (2^k) (dy k/2) ≤ 4*10^9) (k : ℕ) :
    Density (coarse K f k) (cost k) := by
  induction k with
  | zero => simpa only [coarse,cost,dy,pow_zero,div_one,Nat.cast_zero,mul_zero,add_zero] using hk.base hf
  | succ k ih =>
    have hu := (hk.detail f (2^k) (dy k)).weaken (hl k)
    have he : cost (k+1) = 4*10^9+cost k := by unfold cost;push_cast;ring
    rw [he,coarse,dy_succ,pow_succ' (2:ℕ)]
    simpa only [coarse,sub_add_cancel] using hu.plus ih

theorem both_coarse (hm : Best m) (k : ℕ) :
    Density (coarse pulse (Z m) k) (cost k) ∧ Density (coarse mirrorPulse (X m) k) (cost k) := by
  constructor
  · refine density_coarse pulse_ok hm.profile.right (fun a => ?_) k
    exact (le_add_of_nonneg_left (load_nn _ _ _)).trans (first_pass hm (dy_step a))
  · refine density_coarse mirror_ok hm.profile.left (fun a => ?_) k
    exact (le_add_of_nonneg_right (load_nn _ _ _)).trans (first_pass hm (dy_step a))

def cutoff (n : ℕ) := 2*(Nat.log 2 n + 1)

theorem cutoff_est (hn : Step n h) : rad (dy (cutoff n)) ≤ h := by
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hg : n^2 ≤ 2^cutoff n := by
    rw [cutoff,mul_comm (2:ℕ),pow_mul]
    exact Nat.pow_le_pow_left he.le 2
  have hu : dy (cutoff n) ≤ h^2 := by
    rw [←hn.width,div_pow,one_pow,dy]
    have hp : (0:ℝ) < n := by exact_mod_cast hn.nat
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hg)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hn.pos.le
  rw [rad_four (dy_nn _).le]
  apply (pow_le_pow_left₀ (dy_nn _).le hu 3).trans
  rw [←pow_mul]
  exact pow_le_pow_of_le_one hn.pos.le hn.le (by decide)

end Impact.Weave
