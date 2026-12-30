import Impact.Relax.Product
/-! Compress a bounded measurable schedule separately on each cell. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax


variable {M : ℝ} {v : ℝ → Side} {c : Cell} {m : ℝ → Mix}

theorem Lane.on_cell (hv : Lane M v) (hc : c.dom ⊆ unit.dom) :
    Hull M (c.mass (fun t => (v t).q)) (c.mass (fun t => (v t).p)) (c.mass (fun t => (v t).e)) := by
  have hi := hv.p.ig.mono_set hc
  have hj := hv.q.ig.mono_set hc
  have hk := hv.e.ig.mono_set hc
  refine ⟨c.mass_nn (fun t _ => (v t).qn),c.mass_nn (fun t _ => (v t).pn),
    c.mass_nn (fun t _ => (v t).en),?_,?_⟩
  · rw [← c.mass_mul]
    exact setIntegral_mono_on hi (hj.const_mul _) c.meas
      (fun t _ => (side_hull (hv.cap t)).limit)
  intro z
  rw [quartic,← c.mass_mul,← c.mass_mul]
  unfold Cell.mass
  rw [←integral_sub (hi.const_mul _) (hj.const_mul _)]
  exact setIntegral_mono_on ((hi.const_mul _).sub (hj.const_mul _)) hk c.meas
    (fun t _ => (side_hull (hv.cap t)).lower z)

theorem Lane.cost_time (hv : Lane M v) (hc : c.dom ⊆ unit.dom) (a : ℝ) :
    spent a (c.mass (fun t => (v t).q)) (c.mass (fun t => (v t).p)) ≤ c.mass (fun t => (v t).d) := by
  have hi := hv.p.ig.mono_set hc
  have hj := hv.q.ig.mono_set hc
  rw [spent,← c.mass_mul,← c.mass_mul]
  unfold Cell.mass
  rw [←integral_sub (hj.const_mul _) (hi.const_mul _)]
  exact setIntegral_mono_on ((hj.const_mul _).sub (hi.const_mul _)) (hv.share.ig.mono_set hc) c.meas
    (fun t _ => side_spent _ a)

theorem Schedule.fit (h : Schedule M m) (hc : c.dom ⊆ unit.dom) :
    ∃ w : Mix, c.mass (X m) = c.len*w.x ∧ c.mass (Z m) = c.len*w.z ∧
      c.len*w.a ≤ c.mass (square m) ∧ c.len*w.b = c.mass (volumeRate m) := by
  have hh : Both M c.len (c.mass fun t => (m t).buy.q) (c.mass fun t => (m t).buy.p)
      (c.mass fun t => (m t).buy.e) (c.mass fun t => (m t).sell.q) (c.mass fun t => (m t).sell.p)
      (c.mass fun t => (m t).sell.e) := by
    refine ⟨c.pos,h.buy.on_cell hc,h.sell.on_cell hc,?_⟩
    intro a b
    refine (add_le_add (h.buy.cost_time hc a) (h.sell.cost_time hc b)).trans ?_
    have ha := h.buy.share.ig.mono_set hc
    have hb := h.sell.share.ig.mono_set hc
    unfold Cell.mass
    rw [←integral_add ha hb]
    refine le_trans ?_ (show c.mass (fun _ => 1) = c.len by rw [c.mass_const,mul_one]).le
    exact setIntegral_mono_on (ha.add hb) (c.intg continuous_const) c.meas (fun t _ => (m t).space)
  obtain ⟨hx,hz,ha,hb⟩ := hh.match_all
  refine ⟨hh.mix,?_,?_,?_,?_⟩
  · rw [hx]
    exact integral_sub (h.buy.p.ig.mono_set hc) (h.sell.p.ig.mono_set hc)
  · rw [hz]
    exact integral_sub (h.buy.q.ig.mono_set hc) (h.sell.q.ig.mono_set hc)
  · exact ha.trans_eq (integral_add (h.buy.e.ig.mono_set hc) (h.sell.e.ig.mono_set hc)).symm
  · exact hb.trans (integral_add (h.buy.p.ig.mono_set hc) (h.sell.p.ig.mono_set hc)).symm

variable {ι : Type} [Fintype ι]

theorem Schedule.average (h : Schedule M m) (p : Grid ι) :
    ∃ w : ι → Mix, p.Balanced w ∧ p.A w ≤ A m ∧ p.B w = B m ∧
      (∀ i, (p.cell i).mass (X m) = (p.cell i).len*(w i).x) ∧
      (∀ i, (p.cell i).mass (Z m) = (p.cell i).len*(w i).z) := by
  choose w hw using fun i => h.fit (p.inside i)
  refine ⟨w,?_,?_,?_,fun i => (hw i).1,fun i => (hw i).2.1⟩
  · unfold Tiles.Balanced
    simp_rw [←fun i => (hw i).1]
    exact (p.sum_mass _ h.x.ig).trans h.balanced
  · exact (Finset.sum_le_sum fun i _ => (hw i).2.2.1).trans_eq (p.sum_mass _ h.a.ig)
  · unfold Tiles.B
    simp_rw [fun i => (hw i).2.2.2]
    exact p.sum_mass _ h.b.ig

theorem Schedule.table (h : Schedule M m) (p : Grid ι) {δ : ℝ} (hp : p.Mesh δ) :
    ∃ w : ι → Mix, p.Balanced w ∧ p.A w ≤ A m ∧ p.B w = B m ∧
      |I m - p.J w| ≤ ((1*M^2+1*M^2)*(1*M+1*M)+(A m+B m)) * F (2*δ) := by
  obtain ⟨w,hw,ha,hb,hx,hz⟩ := h.average p
  have he := p.err_mat hp _ _ hx hz
  have hs : (∑ i, (p.cell i).len*(w i).x^2) ≤ A m :=
    le_trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (w i).x_sq
      (p.cell i).pos.le)) ha
  have ht : (∑ i, (p.cell i).len*(w i).z^2) ≤ B m :=
    (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (w i).z_sq
      (p.cell i).pos.le)).trans_eq hb
  have hh : 2 * |p.J w - p.small (X m) (Z m)| ≤ F (2*δ)*(A m+B m) :=
    he.trans (mul_le_mul_of_nonneg_left (add_le_add hs ht) (F_nn _))
  have hm := abs_sub_le (I m) (p.small (X m) (Z m)) (p.J w)
  rw [abs_sub_comm (p.small _ _)] at hm
  have hi : |I m - p.small (X m) (Z m)| ≤ (1*M^2+1*M^2)*(1*M+1*M)*F (2*δ) :=
    Field.error p hp h.x h.z
  refine ⟨w,hw,ha,hb,?_⟩
  linarith only [hh,hm,hi,abs_nonneg (p.J w - p.small (X m) (Z m))]

end Impact.Relax
