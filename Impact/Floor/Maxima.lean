import Impact.Floor.Double
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset Ritter
variable {n k : ℕ} {h s g L : ℝ} {w : Fin n → Mix}

theorem low_price (hn : 0 < n) (hs : GridSafe n hn s) (hw : (equal n hn).Balanced w) :
    (equal n hn).price w ≤ s := by
  let p := equal n hn
  change p.price w ≤ s
  apply max_le hs.1
  rcases (p.A_nn w).eq_or_lt with he|ha
  · rw [←he,Real.sqrt_zero,mul_zero,zero_mul,div_zero]; exact hs.1
  rcases (p.B_nn w).eq_or_lt with he|hb
  · rw [←he,Real.sqrt_zero,mul_zero,div_zero];exact hs.1
  let x := Real.sqrt (p.A w)
  let y := Real.sqrt (p.B w)
  have hx : 0 < x := Real.sqrt_pos.2 ha
  have hy : 0 < y := Real.sqrt_pos.2 hb
  have hx2 : x^2=p.A w := Real.sq_sqrt ha.le
  have hy2 : y^2=p.B w := Real.sq_sqrt hb.le
  have hk := div_pos hy hx
  have hh := hs.2 _ (p.balanced_mul w _ hk.le hw)
  change 0 ≤ p.J _ + s*p.D _ at hh
  rw [Tiles.D_eq,Tiles.J_mul,Tiles.A_mul,Tiles.B_mul,←hx2,←hy2] at hh
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hx) hy)).2
  change -p.J w ≤ s * (2*x*y)
  have he : (y/x)^3*p.J w + s*((y/x)^4*x^2+(y/x)^2*y^2) =
      (y/x)^3*(p.J w+s*(2*x*y)) := by field_simp;ring
  rw [he] at hh
  linarith only [nonneg_of_mul_nonneg_right hh (pow_pos hk 3)]

theorem code_le (hn : 0 < n) (M : ℕ) : Net.table n M hn ≤ grid_threshold n hn := by
  apply Finset.sup'_le
  intro u _
  have hs := (grid_cutoff hn _).2 le_rfl
  unfold Net.value
  split
  next hu => exact low_price hn hs (Net.book_balanced hn u hu)
  next => exact hs.1

theorem too_small (hn : 0 < n) :
    grid_threshold n hn < threshold :=
  sub_pos.mp ((by have ht := tiny_pos;have hp : 0 < (n:ℝ) := by exact_mod_cast hn
                  positivity : 0 < tiny^3/(2*(n:ℝ)^2)).trans_le (all_grids hn))

theorem reserve (hn : 0 < n) (hw : (equal n hn).Balanced w) :
    tiny^3/(2*(n:ℝ)^2)*(equal n hn).D w ≤
      (equal n hn).J w + threshold*(equal n hn).D w := by
  have ht := ((grid_cutoff hn _).2 le_rfl).2 _ hw
  linarith only [ht,mul_le_mul_of_nonneg_right (all_grids hn) ((equal n hn).D_nn w)]

end Impact.Floor
