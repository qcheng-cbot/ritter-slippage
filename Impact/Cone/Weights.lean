import Impact.Cone.Scalar

/-! The tilted prices are minorants only on the weighted edges.
Nonnegativity of the original defect controls the omitted part. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Cone
open Impact.Gap

variable {ι : Type} [Fintype ι] {p Y x : ℝ → ℝ} {a : ι → ℝ → ℝ} {C : ι → ι → ℝ}

def charge (C k : ι → ι → ℝ) (R U V : ι → ℝ) :=
  ∑ i, ∑ j, C i j * (westFee (k i j) * (V i * R j) + eastFee (k i j) * (R i * V j)
    - (2*k i j) * (U i * U j))

theorem pointwise (s : Signal p Y x) (ha : Split p a) {k : ι → ι → ℝ}
    (hc : ∀ i j, 0 ≤ C i j) (hk : ∀ i j, 0 < k i j)
    {t u z : ℝ} (ht : t ∈ unit.dom) (hu : u ∈ unit.dom)
    (he : (∑ i, ∑ j, C i j * (a i t * a j u)) ≤ z * (d*q p t*leftP p u)) :
    (∑ i, ∑ j, C i j * spread (a i) (a j) x (k i j) (t,u)) ≤ z * rem p Y x (t,u) := by
  have hd : 0 < d := by norm_num [d]
  apply le_of_mul_le_mul_left _ hd
  have h₁ : d * (∑ i, ∑ j, C i j * spread (a i) (a j) x (k i j) (t,u)) ≤
      (∑ i, ∑ j, C i j * (a i t * a j u)) * defect (x t) (x u) := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hm := mul_le_mul_of_nonneg_left (tilted (hk i j) (x t) (x u))
      (mul_nonneg (hc i j) (mul_nonneg (ha.nn i _ ht) (ha.nn j _ hu)))
    simp only [spread,w]
    linarith only [hm]
  refine h₁.trans ((mul_le_mul_of_nonneg_right he (defect_nn _ _)).trans ?_)
  rw [←full_rem s (unit.sub ht) (unit.sub hu)]
  exact le_of_eq (by ring)

theorem charges {Z f g : ℝ → ℝ} (s : Signal p Y x) (ha : Split p a) (he : Edge p a C)
    {k : ι → ι → ℝ} (hc : ∀ i j, 0 ≤ C i j) (hk : ∀ i j, 0 < k i j)
    (hs : Weak Y Z) (hl : Weak (leftP p) f) (hr : Weak (flip (q p)) (flip g)) :
    charge C k (fun i => R (a i)) (fun i => U (a i) x) (fun i => V (a i) x)
      ≤ 70*prodI Z (cent Y) - ((175:ℝ)/4)*prodI f (mL p x) - ((105:ℝ)/4)*prodI g (mR p x) := by
  apply ge_of_tendsto (s.energy hs hl hr)
  filter_upwards [he] with n hn
  let g := fun (i j : ι) (r : ℝ × ℝ) => C i j * spread (a i) (a j) x (k i j) r
  have ig (i j : ι) : Integrable (g i j) (rect unit unit) :=
    (spread_int _ s.cx (ha.ig i) (ha.ig j)).const_mul _
  have ig' (i : ι) : Integrable (fun r => ∑ j, g i j r) (rect unit unit) :=
    integrable_finset_sum _ fun j _ => ig i j
  have hh : charge C k (fun i => R (a i)) (fun i => U (a i) x) (fun i => V (a i) x) =
      ∫ r, ∑ i, ∑ j, g i j r ∂rect unit unit := by
    rw [integral_finset_sum _ (fun i _ => ig' i)]
    unfold charge
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => ig i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [←spread_eq _ s.cx (ha.ig i) (ha.ig j), ←integral_const_mul]
  rw [hh]
  apply integral_mono_ae (integrable_finset_sum _ (fun i _ => ig' i)) (area_int _ _ (step_pos n) s.rem_cont)
  unfold rect
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (unit.meas.prod unit.meas)] with r hr
  exact pointwise s ha hc hk hr.1 hr.2 (hn _ hr.1 _ hr.2)

def loads (C k : ι → ι → ℝ) (i j : ι) :=
  C i j * westFee (k i j) + C j i * eastFee (k j i)
def tiltedC (C k : ι → ι → ℝ) (i j : ι) := C i j * k i j

theorem charge_eq (C k : ι → ι → ℝ) (R U V : ι → ℝ) :
    charge C k R U V = (∑ i, (∑ j, loads C k i j * R j) * V i)
      - ∑ i, ∑ j, Edges (tiltedC C k) i j * U i * U j := by
  have he : charge C k R U V =
      (∑ i, ∑ j, C i j * westFee (k i j) * V i * R j) +
      (∑ i, ∑ j, C i j * eastFee (k i j) * R i * V j)
        - ((∑ i, ∑ j, tiltedC C k i j * U i * U j) + (∑ i, ∑ j, tiltedC C k i j * U i * U j)) := by
    simp only [charge,← Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold tiltedC
    ring
  rw [he,transpose_sum (fun i j => C i j * eastFee (k i j)) V R]
  conv_lhs =>
    rhs
    rhs
    rw [transpose_sum (tiltedC C k) U U]
  simp only [loads,Edges,add_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Impact.Cone
