import Impact.Mesh.Potential
/-! Bound the effect of truncation by the oscillation of a price,
since the signed mass is unchanged in each shortened cell. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Mesh
open Phase
variable {ι : Type} [Fintype ι] {c d : Cell} {h : ℝ}
  {p : Tiles c ι} {q : Tiles d ι} {x z y w : ι → ℝ} {f : ℝ → ℝ}

structure Trim (p : Tiles c ι) (q : Tiles d ι) (h : ℝ) : Prop where
  width : p.Mesh h
  part : ∀ i, (q.cell i).dom ⊆ (p.cell i).dom
  few : ∃ s : Finset ι, s.card ≤ 2 ∧ ∀ i ∉ s, q.cell i = p.cell i

structure Same (p : Tiles c ι) (x : ι → ℝ) (q : Tiles d ι) (y : ι → ℝ) : Prop where
  xb : ∀ i, |x i| ≤ 1200
  yb : ∀ i, |y i| ≤ 1200
  mass : ∀ i, (p.cell i).len * x i = (q.cell i).len * y i

theorem Trim.mesh (ht : Trim p q h) : q.Mesh h := by
  intro i
  have he := ht.part i (show (q.cell i).b ∈ (q.cell i).dom from ⟨(q.cell i).lt,le_rfl⟩)
  have hu := he.2
  have hl : (p.cell i).a ≤ (q.cell i).a := by
    by_contra! hbad
    exact (lt_irrefl _) (ht.part i (show (p.cell i).a ∈ (q.cell i).dom from ⟨hbad,he.1.le⟩)).1
  exact (sub_le_sub hu hl).trans (ht.width i)

theorem Calm.err (hf : Calm f) (c d : Cell) (hl : c.len ≤ h)
    (hs : d.dom ⊆ c.dom) (hd : d.len ≤ h) {b : ℝ} (hb : |b| ≤ 1200) :
    |d.mass f*b - f c.a * (d.len*b)| ≤ 10000000*h*rad h := by
  have he : |d.mass f - d.len * f c.a| ≤ d.len*(3600*rad h) := by
    rw [← d.mass_const (f c.a), ← d.mass_sub hf.cont continuous_const,← d.mass_const (3600*rad h)]
    apply (Strict.abs_mass _).trans
    apply d.mass_mono (hf.cont.sub continuous_const).abs continuous_const
    intro t ht
    have hv := hs ht
    have hh := c.pos.trans_le hl
    have h1 : |t-c.a| ≤ |h| := by
      rw [abs_of_pos hh,abs_of_pos (sub_pos.mpr hv.1)]
      exact (sub_le_sub hv.2 (le_refl c.a)).trans hl
    exact (hf.osc t _).trans (mul_le_mul_of_nonneg_left (rad_mono h1) (by norm_num))
  rw [show d.mass f*b - f c.a * (d.len*b) = (d.mass f-d.len*f c.a)*b by ring,
    abs_mul]
  have hr := rad_nn h
  apply (mul_le_mul he hb (abs_nonneg _) (by have := d.pos;positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right hd hr,mul_nonneg (c.pos.le.trans hl) hr]

theorem Calm.change (hf : Calm f) (ht : Trim p q h) (hs : Same p x q y) (hh : 0 < h) :
    |total p x f - total q y f| ≤ 40000000*h*rad h := by
  classical
  obtain ⟨s,hs',hu⟩ := ht.few
  let g := fun i => (p.cell i).mass f*x i - (q.cell i).mass f*y i
  have he (i) (hi : i ∉ s) : g i = 0 := by
    have m := hs.mass i
    rw [hu i hi] at m
    unfold g
    rw [hu i hi,mul_left_cancel₀ (p.cell i).pos.ne' m,sub_self]
  have hg : |total p x f - total q y f| = |∑ i ∈ s, g i| := by
    unfold total
    rw [←Finset.sum_sub_distrib]
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => he i hi)).symm
  rw [hg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ s, 20000000*h*rad h := by
      apply Finset.sum_le_sum
      intro i _
      have ha := abs_le.mp (hf.err (p.cell i) _ (ht.width i) Subset.rfl (ht.width i) (hs.xb i))
      have hb := hf.err (p.cell i) _ (ht.width i) (ht.part i) (ht.mesh i) (hs.yb i)
      rw [← hs.mass] at hb
      unfold g
      rw [abs_le]
      constructor <;> linarith only [ha.1,ha.2,(abs_le.mp hb).1,(abs_le.mp hb).2]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc : (s.card:ℝ) ≤ 2 := by exact_mod_cast hs'
      linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hh.le (rad_nn h))]

theorem Trim.mat (ht : Trim p q h) (hx : Same p x q y) (hz : Same p z q w) (hh : 0 < h) :
    |mixed p x p z-mixed q y q w| ≤ 80000000*h*rad h := by
  have ha := (before_calm p hz.xb).change ht hx hh
  have hb := (after_calm q hx.yb).change ht hz hh
  rw [←before_total,←before_total] at ha
  rw [←after_total,←after_total] at hb
  exact (abs_sub_le _ (mixed q y p z) _).trans (by linarith only [ha,hb])

end Impact.Mesh
