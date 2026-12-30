import Impact.Rate.Insert
/-! The only change in impact is the interaction across the cut. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {f g u v : ℝ → ℝ} {h c : ℝ}

theorem expand_add (hf : Nice f) (hu : Nice u) (hg : Nice g) (hv : Nice v) :
    form unit unit (fun t => f t+u t) (fun t => g t+v t) =
    form unit unit f g + form unit unit u v +
      (form unit unit f v + form unit unit u g) := by
  have hi : Integrable (fun p => integrand f g p + integrand u v p) pairs :=
    (hf.form_ig hg).add (hu.form_ig hv)
  have hj : Integrable (fun p => integrand f v p + integrand u g p) pairs :=
    (hf.form_ig hv).add (hu.form_ig hg)
  unfold form
  rw [←integral_add (hf.form_ig hg) (hu.form_ig hv),←integral_add (hf.form_ig hv) (hu.form_ig hg),
    ←integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with p
  simp only [integrand]
  ring

theorem expand_sub (hf : Nice f) (hu : Nice u) (hg : Nice g) (hv : Nice v) :
    form unit unit (fun t => f t-u t) (fun t => g t-v t) =
    form unit unit f g + form unit unit u v -
      (form unit unit f v + form unit unit u g) := by
  have hi : Integrable (fun p => integrand f g p + integrand u v p) pairs :=
    (hf.form_ig hg).add (hu.form_ig hv)
  have hj : Integrable (fun p => integrand f v p + integrand u g p) pairs :=
    (hf.form_ig hv).add (hu.form_ig hg)
  unfold form
  rw [←integral_add (hf.form_ig hg) (hu.form_ig hv),←integral_add (hf.form_ig hv) (hu.form_ig hg),
    ←integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with p
  simp only [integrand]
  ring

theorem backwards (hh : h ≤ 0) (c : ℝ) (f g : ℝ → ℝ) :
    skew h (early c f) (late c g) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with p
  rw [Pi.zero_apply]
  by_cases ht : p.1 ≤ c
  · by_cases hu : c < p.2
    · rw [flow,ret,G_zero (by linarith),zero_mul]
    simp only [flow,late,indicator,mem_Ioi,if_neg hu,mul_zero]
  simp only [flow,early,indicator,mem_Iic,if_neg ht,zero_mul,mul_zero]

theorem change_impact (hf : Held f) (hg : Held g) (hh : 0 ≤ h) (c : ℝ) :
    factor h * form unit unit (insertGap h c f) (insertGap h c g) - form unit unit f g =
    skew h (late c f) (early c g) - skew 0 (late c f) (early c g) := by
  have f1 := held_early hf c
  have f2 := held_late hf c
  have g1 := held_early hg c
  have g2 := held_late hg c
  have he := expand_add f1.nice f2.nice g1.nice g2.nice
  rw [add_parts,add_parts,←skew_zero (early _ _) (late _ _),backwards le_rfl] at he
  unfold insertGap
  rw [expand_add (lift_held f1 le_rfl hh).nice (lift_held f2 hh le_rfl).nice
    (lift_held g1 le_rfl hh).nice (lift_held g2 hh le_rfl).nice,
    mul_add,mul_add,mul_add,same_form f1 g1 le_rfl hh,same_form f2 g2 hh le_rfl,
    scaled_form f1 g2 le_rfl hh hh le_rfl,scaled_form f2 g1 hh le_rfl le_rfl hh,
    backwards (by linarith),sub_zero,skew_zero,he]
  ring

end Impact.Rate

