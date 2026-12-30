import Impact.Arithmetic
/-! Quantization of a rational approximation. The code needs no real
comparison or exact test on radical expressions. -/
namespace Impact.Fast
open Numeric

abbrev Bin (D H : ℕ) := Fin (2*(H+2)*D+1)

def bucket (D H : ℕ) (f : Eval) : Bin D H :=
  ⟨min ⌊(f D + (H+2)) * (D:ℚ)⌋₊ (2*(H+2)*D),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem bucket_spec {D H : ℕ} (hd : 0 < D) {f : Eval} {x : ℝ}
    (hf : Good f x) (hx : |x| ≤ H) :
    (x+(H+2))*D-2 ≤ ((bucket D H f).val:ℝ) ∧
    ((bucket D H f).val:ℝ) ≤ (x+(H+2))*D+1 := by
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have he := hf D hd
  have he' := he.trans (div_le_self zero_le_one (by exact_mod_cast hd : (1:ℝ) ≤ D))
  let t : ℚ := (f D + (H+2)) * (D:ℚ)
  have hm : (t:ℝ) = ((f D:ℝ) + (H+2)) * D := by simp [t]
  have hh : 0 ≤ (t:ℝ) := by
    rw [hm]
    exact mul_nonneg (by linarith only [abs_le.mp he',abs_le.mp hx]) hD.le
  have hu : (t:ℝ) ≤ ((2*(H+2)*D:ℕ):ℝ) := by
    rw [hm];push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [abs_le.mp he',abs_le.mp hx]) hD.le
  have ha : (⌊t⌋₊:ℝ) ≤ (t:ℝ) :=
    (Rat.cast_le (K:=ℝ)).mpr (Nat.floor_le (by exact_mod_cast hh)) |>.trans_eq rfl
  have hb : (t:ℝ) < (⌊t⌋₊:ℝ)+1 := by
    simpa using (Rat.cast_lt (K:=ℝ)).2 (Nat.lt_floor_add_one t)
  have hc : ⌊t⌋₊ ≤ 2*(H+2)*D := by exact_mod_cast ha.trans hu
  have ht : (bucket D H f).val = ⌊t⌋₊ := min_eq_left hc
  have hw := (le_div_iff₀ hD).mp he
  have hz := abs_le.mp (by simpa only [abs_mul,abs_of_pos hD] using hw :
      |((f D:ℝ)-x)*D| ≤ 1)
  rw [ht]
  constructor <;> linarith only [ha,hb,hm,hz]

theorem bucket_match {D H : ℕ} (hd : 0 < D) {f g : Eval} {x y : ℝ}
    (hf : Good f x) (hg : Good g y) (hx : |x| ≤ H) (hy : |y| ≤ H)
    (h : bucket D H f = bucket D H g) : |x-y| ≤ 3/(D:ℝ) := by
  have h1 := bucket_spec hd hf hx
  have h2 := bucket_spec hd hg hy
  rw [h] at h1
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  rw [le_div_iff₀ hD,← abs_of_pos hD,← abs_mul]
  exact abs_le.mpr ⟨by linarith only [h1,h2], by linarith only [h1,h2]⟩

end Impact.Fast
