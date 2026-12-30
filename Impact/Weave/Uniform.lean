import Impact.Weave.Control
/-! The projected fields approximate both true prices, including the endpoints. -/
noncomputable section
namespace Impact.Weave
open Set MeasureTheory Strict Mesh Phase Moving Relax
variable {f g : ℝ → ℝ} {c : Cell} {l h t : ℝ} {n : ℕ} {ι : Type} [Fintype ι]

theorem cell_est (hf : Field 1200 f) (hg : IntegrableOn g c.dom)
    (hl : ∀ t ∈ c.dom, l ≤ g t) {y : ℝ} (hy : |y| ≤ 1200) (hm : c.len*y = c.mass f) :
    |c.mass (fun t => g t*f t) - c.mass g*y| ≤ 2400*(c.mass g-l*c.len) := by
  have hi : IntegrableOn (fun t => g t-l) c.dom := hg.sub (c.intg continuous_const)
  have hv : IntegrableOn f c.dom := (Choice.Nice.ii ⟨_,hf⟩ c.a c.b).1
  have he : c.mass (fun t => g t-l) = c.mass g-l*c.len := by
    rw [Cell.mass,integral_sub hg (c.intg continuous_const)]
    change c.mass g - c.mass (fun _ => l) = _
    rw [Cell.mass_const,mul_comm c.len]
  have hn : 0 ≤ c.mass g-l*c.len := he ▸ c.mass_nn (fun t ht => sub_nonneg.mpr (hl t ht))
  have hh : |c.mass (fun t => (g t-l)*f t)| ≤ (c.mass g-l*c.len)*1200 := by
    rw [←he,Cell.mass,Cell.mass,←integral_mul_const]
    apply abs_integral_le_integral_abs.trans
    apply setIntegral_mono_on (mult_ig hi ⟨_,hf⟩).abs (hi.mul_const 1200) c.meas
    intro t ht
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hl t ht))]
    exact mul_le_mul_of_nonneg_left (hf.bound _) (sub_nonneg.mpr (hl t ht))
  have ht : c.mass (fun t => (g t-l)*f t) = c.mass (fun t => g t*f t) - l*(c.len*y) := by
    simp only [sub_mul]
    rw [hm,Cell.mass,integral_sub (mult_ig hg ⟨_,hf⟩) (hv.const_mul l),integral_const_mul]
    rfl
  have hu := mul_le_mul_of_nonneg_left hy hn
  rw [←abs_of_nonneg hn,←abs_mul,abs_of_nonneg hn] at hu
  rw [ht,abs_le] at hh
  rw [abs_le] at hu ⊢
  constructor <;> linarith only [hh.1,hh.2,hu.1,hu.2]

theorem total_est (hf : Field 1200 f) (hg : IntegrableOn g unit.dom)
    (p : Grid ι) (L : ι → ℝ) (hl : ∀ i, ∀ t ∈ (p.cell i).dom, L i ≤ g t)
    (hb : unit.mass g - ∑ i, L i * (p.cell i).len ≤ F (2*h)) :
    |unit.mass (fun t => g t*f t) - total p (read p f) g| ≤ 2400*F (2*h) := by
  rw [total,←p.sum_mass _ (mult_ig hg ⟨_,hf⟩),←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2400))
  rw [← p.sum_mass g hg,←Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => cell_est hf (hg.mono_set (p.inside i))
    (hl i) (read_bound p hf i) (read_mass p f i)

theorem prices_dom (hf : Field 1200 f) (hn : Step n h) (ht : t ∈ unit.dom) :
    let p := equal n hn.nat
    |past f t - before p (read p f) t| ≤ 7200*rad h ∧
    |future f t - after p (read p f) t| ≤ 7200*rad h := by
  let p := equal n hn.nat
  have he : p.Mesh h := by rw [←hn.width];exact equal_mesh hn.nat
  obtain ⟨i,hi,_⟩ := p.cover t ht
  have ha := total_est hf (G_intL unit t) p (fun j => low (p.cell i) (p.cell j))
    (fun j u hu => low_le _ _ t hi u hu) (p.row_bound he i hi)
  have hb := total_est hf (G_intR unit t) p (fun j => low (p.cell j) (p.cell i))
    (fun j u hu => low_le _ _ u hu t hi) (p.col_bound he i hi)
  have hc : 2400*F (2*h) ≤ 7200*rad h := by
    have hh := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn.pos.le
    rw [F,posPow_of_nonneg _ hh,←rad_eq hh,rad_mul]
    have hu := rho_bounds.2
    unfold ρ at hu
    linarith only [mul_le_mul_of_nonneg_right hu (rad_nn h),rad_nn h]
  exact ⟨ha.trans hc,hb.trans hc⟩

theorem prices_unit (hf : Field 1200 f) (hn : Step n h) (ht : t ∈ Icc (0:ℝ) 1) :
    let p := equal n hn.nat
    |past f t - before p (read p f) t| ≤ 14400*rad h ∧
    |future f t - after p (read p f) t| ≤ 14400*rad h := by
  let p := equal n hn.nat
  rcases ht.1.eq_or_lt with ht'|ht'
  · subst t
    have hu := prices_dom hf hn (t:=h) ⟨hn.pos,hn.le⟩
    have h1 := pot' hf ht (show h ∈ Icc (0:ℝ) 1 from ⟨hn.pos.le,hn.le⟩)
    have h2 := pot hf ht (show h ∈ Icc (0:ℝ) 1 from ⟨hn.pos.le,hn.le⟩)
    have h3 := (before_calm p (read_bound p hf)).osc h 0
    have h4 := (after_calm p (read_bound p hf)).osc h 0
    rw [sub_zero] at h1 h2 h3 h4
    have h5 := abs_le.mp hu.1
    have h6 := abs_le.mp hu.2
    dsimp only
    rw [abs_le] at h1 h2 h3 h4
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2]
  · have hu := prices_dom hf hn (show t ∈ unit.dom from ⟨ht',ht.2⟩)
    have hh : 7200*rad h ≤ 14400*rad h := by linarith only [rad_nn h]
    exact ⟨hu.1.trans hh, hu.2.trans hh⟩

end Impact.Weave
