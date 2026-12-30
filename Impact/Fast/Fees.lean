import Impact.Fast.Alphabet
/-! With the two aggregate counts fixed in advance, each input letter
gives its own speed, signed root and energy independently. -/
namespace Impact.Fast
open Numeric
namespace Fees
variable {M : ℕ}

def share (c : Digit M) : ℚ := (c.val:ℚ) * qt M
def duration (a : Pair M) : ℚ := ((a.2.val:ℚ)+1) * qt M
def volume (a : Pair M) (r : Digit M) : ℚ := share a.1 * share r
def energy (a : Pair M) (r : Digit M) : ℚ := (volume a r)^2 / duration a
def rootEval (a : Pair M) (r : Digit M) := rad (const (duration a * volume a r))

def program (k : ℕ) (g : Pair M) : Channel (Letter M) where
  x a := volume a.1 g.2 - volume a.2 g.1
  z a := sub (rootEval a.1 g.2) (rootEval a.2 g.1)
  e a := 1/(N k:ℚ) * (energy a.1 g.2 + energy a.2 g.1)

def allowance (M : ℕ) := 2*(M+2)

noncomputable section

def root (a : Pair M) (r : Digit M) := Real.sqrt ((duration a:ℝ) * volume a r)

theorem root_good (a : Pair M) (r : Digit M) : Good (rootEval a r) (root a r) := by
  simpa only [Rat.cast_mul,root] using (good_const (duration a * volume a r)).rad

theorem share_unit (c : Digit M) : (share c:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  have h : (c.val:ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ c.isLt
  rw [share,Rat.cast_mul,qt_eq,Rat.cast_natCast,Net.tick,← mul_div_assoc,mul_one]
  exact ⟨by positivity,div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem duration_unit (a : Pair M) :
    (duration a:ℝ) ∈ Set.Icc (1/((M:ℝ)+2)) 1 := by
  have h : (a.2.val:ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ a.2.isLt
  rw [duration,Rat.cast_mul,qt_eq,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,
    Net.tick,← mul_div_assoc,mul_one]
  exact ⟨div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) a.2.val]) (by positivity),
    div_le_one_of_le₀ (by linarith) (by positivity)⟩

theorem volume_unit (a : Pair M) (r : Digit M) : (volume a r:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  rw [volume,Rat.cast_mul]
  exact ⟨mul_nonneg (share_unit _).1 (share_unit _).1,
    mul_le_one₀ (share_unit _).2 (share_unit _).1 (share_unit _).2⟩

theorem energy_bound (a : Pair M) (r : Digit M) :
    (energy a r:ℝ) ∈ Set.Icc (0:ℝ) (M+2) := by
  have hd := (duration_unit a).1
  have hp : 0 < (duration a:ℝ) := lt_of_lt_of_le (by positivity) hd
  rw [energy,Rat.cast_div,Rat.cast_pow]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 1 / (1/((M:ℝ)+2)) := div_le_div₀
      (by norm_num) (pow_le_one₀ (volume_unit a r).1 (volume_unit a r).2) (by positivity) hd
    _ = _ := by rw [one_div_one_div]

theorem root_unit (a : Pair M) (r : Digit M) : root a r ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  exact (Real.sqrt_le_sqrt (mul_le_one₀ (duration_unit _).2 (volume_unit _ _).1
    (volume_unit _ _).2)).trans_eq Real.sqrt_one

theorem diff {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |a-b| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

def spec (k : ℕ) (g : Pair M) : (program k g).Spec (allowance M) where
  z a := root a.1 g.2 - root a.2 g.1
  exactZ a := (root_good _ _).sub (root_good _ _)
  speed a := by
    change |((volume a.1 g.2 - volume a.2 g.1:ℚ):ℝ)| ≤ 1
    rw [Rat.cast_sub]
    exact diff (volume_unit _ _) (volume_unit _ _)
  root a := diff (root_unit _ _) (root_unit _ _)
  energy a := by
    have hu := energy_bound a.1 g.2
    have hv := energy_bound a.2 g.1
    have hd := add_nonneg hu.1 hv.1
    have hn : (1:ℝ) ≤ N k := by exact_mod_cast N_pos k
    simp only [program,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_one]
    rw [abs_of_nonneg (mul_nonneg (by positivity) hd)]
    apply (mul_le_of_le_one_left hd (div_le_self zero_le_one hn)).trans
    unfold allowance;push_cast;linarith [hu.2,hv.2]

end
end Fees
end Impact.Fast
