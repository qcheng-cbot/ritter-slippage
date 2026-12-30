import Impact.Mesh.Osc
/-! Evaluating one family of prices against two grids. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Mesh
open Phase
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c d : Cell}

def total (p : Tiles c ι) (x : ι → ℝ) (f : ℝ → ℝ) := ∑ i, (p.cell i).mass f * x i

structure Calm (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  osc : ∀ u v, |f u-f v| ≤ 3600*rad (u-v)

def average (p : Tiles c ι) (x : ι → ℝ) (K : ℝ → ℝ → ℝ) (u : ℝ) := total p x (K u)

theorem prices (p : Tiles c ι) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1200) (K : ℝ → ℝ → ℝ)
    (hg : ∀ t, IntegrableOn (K t) c.dom)
    (hh : ∀ d : Cell, Continuous (fun t => d.mass (K t)))
    (hd : ∀ u v, c.mass (fun t => |K u t-K v t|) ≤ 3*rad (u-v)) :
    Calm (average p x K) := by
  constructor
  · unfold average total
    exact continuous_finset_sum _ fun i _ => (hh _).mul continuous_const
  intro u v
  let g := fun t => |K u t-K v t|
  have hi : IntegrableOn g c.dom := ((hg u).sub (hg v)).abs
  unfold average total
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, (p.cell i).mass g * 1200 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul,abs_mul,Cell.mass,Cell.mass,← integral_sub ((hg u).mono_set (p.inside i))
        ((hg v).mono_set (p.inside i))]
      exact mul_le_mul abs_integral_le_integral_abs (hx i) (abs_nonneg _)
        ((p.cell i).mass_nn fun _ _ => abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,p.sum_mass g hi]
      unfold g
      linarith only [hd u v]

def before (p : Tiles c ι) (x : ι → ℝ) := average p x fun t u => G (t-u)
def after (p : Tiles c ι) (x : ι → ℝ) := average p x fun t u => G (u-t)

theorem before_calm (p : Tiles c ι) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1200) :
    Calm (before p x) := by
  refine prices p hx _ (G_intL _) ?_ (outside' c)
  intro e
  simp only [row]
  fun_prop

theorem after_calm (p : Tiles c ι) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1200) :
    Calm (after p x) := by
  refine prices p hx _ (G_intR _) ?_ (outside c)
  intro e
  simp only [col]
  fun_prop

def mixed (p : Tiles c ι) (x : ι → ℝ) (q : Tiles d κ) (z : κ → ℝ) :=
  ∑ i, ∑ j, W (p.cell i) (q.cell j) * x i * z j

theorem before_total (p : Tiles c ι) (x : ι → ℝ) (q : Tiles d κ) (z : κ → ℝ) :
    mixed p x q z = total p x (before q z) := by
  unfold mixed total before average total
  apply Finset.sum_congr rfl
  intro i _
  let r (j : κ) (t : ℝ) := (q.cell j).mass (fun u => G (t-u)) * z j
  have hi (j : κ) (_ : j ∈ Finset.univ) : IntegrableOn (r j) (p.cell i).dom := by
    apply Cell.intg
    simp only [r,row]
    fun_prop
  rw [Cell.mass,integral_finset_sum _ hi,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [r]
  rw [W_row,integral_mul_const,Cell.mass]
  ring

theorem after_total (p : Tiles c ι) (x : ι → ℝ) (q : Tiles d κ) (z : κ → ℝ) :
    mixed p x q z = total q z (after p x) := by
  unfold mixed total after average total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let r (i : ι) (t : ℝ) := (p.cell i).mass (fun u => G (u-t)) * x i
  have hi (i : ι) (_ : i ∈ Finset.univ) : IntegrableOn (r i) (q.cell j).dom := by
    apply Cell.intg
    simp only [r,col]
    fun_prop
  rw [Cell.mass,integral_finset_sum _ hi,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [r]
  rw [W_col,integral_mul_const,Cell.mass]

end Impact.Mesh
