import Impact.Rate.Moments
/-! Freeze the affine chord at a turning point, then choose one fixed cell. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

open Phase

def volumeMean (p a b : ℝ → ℝ) (t : ℝ) :=
  p t*a t^2 + (1-p t)*b t^2

structure Snapshot (I : Cell) (v : ℝ → ℝ) (k d y ρ H : ℝ) : Prop where
  full : y*I.len ≤ I.mass (mag v)
  error : I.mass (fun t => residue d k v t ^ 2) ≤ ρ*I.len
  small : ∀ r ∈ Icc H (2*H), Moving.sq (avg (clipTo I v) r) ≤ level I y/4

def Supply (x : ℕ → ℝ → ℝ) (k d y : ℝ) : Prop :=
  ∀ ρ, 0 < ρ → ∃ I : Cell, 0 < I.a ∧ I.b ≤ 1 ∧
    ∀ H, 0 < H → 2*H ≤ I.len → ∀ᶠ n in tailFilter, Snapshot I (x n) k d y ρ H

variable {x u : ℕ → ℝ → ℝ} {m : ℝ → Mix} {a b p E : ℝ → ℝ}
    {I : Cell} {L c R e W ρ y : ℝ}

theorem choose_cell (hp : Continuous p) (ha : Continuous a) (hb : Continuous b)
    (g : Arc m p a b L c R e) (hz : net p a b c = 0)
    (hy : 0 < y) (hy' : 2*y < volumeMean p a b c) (W : ℝ) (hr : 0 < ρ) :
    ∃ I : Cell, 0 < I.a ∧ I.b ≤ 1 ∧
      (∀ᵐ t : ℝ, t ∈ I.dom → 2*y ≤ volumeRate m t) ∧
      (∀ᵐ t : ℝ, t ∈ I.dom → slack m (a c) (b c) W t ≤ ρ/2) ∧
      (∀ᵐ t : ℝ, t ∈ I.dom → |X m t| ≤ y/16) := by
  let price (t : ℝ) := (-W)*Bins.pred (a c) (b c) 0 (p t) (a t) (b t)
  have h := g.twin c (center g.rad c)
  have he : price c = 0 := by
    unfold price
    rw [Bins.pred_self h.apos h.bpos]
    simp [Bins.toll]
  have hq : Continuous price := by unfold price Bins.pred spent;fun_prop
  have hv : Continuous (volumeMean p a b) := by unfold volumeMean;fun_prop
  have hx : Continuous (net p a b) := by unfold net blend;fun_prop
  have h1 : ∀ᶠ t in 𝓝 c, 2*y < volumeMean p a b t := hv.continuousAt.eventually
    (lt_mem_nhds hy')
  have h2 : ∀ᶠ t in 𝓝 c, price t < ρ/2 :=
    hq.continuousAt.eventually (gt_mem_nhds (by rw [he];exact half_pos hr))
  have h3 : ∀ᶠ t in 𝓝 c, |net p a b t| < y/16 :=
    hx.abs.continuousAt.eventually (gt_mem_nhds (by dsimp only;rw [hz,abs_zero];positivity))
  obtain ⟨r,hr',ht⟩ := Phase.near ((window g.rad c).and (h1.and (h2.and h3)))
  let C : Cell := ⟨c,c+r/2,by linarith⟩
  have hw : C.dom ⊆ win c r := by
    intro t ht
    change c < t ∧ t ≤ c+r/2 at ht
    exact ⟨by linarith,by linarith⟩
  refine ⟨C,(g.inside (center g.rad c)).1,(g.inside
    (ht C.b (hw ⟨C.lt,le_rfl⟩)).1).2,?_,?_,?_⟩
  · filter_upwards [g.realize] with t hg
    intro hs
    obtain ⟨h0,h1,_⟩ := ht t (hw hs)
    obtain ⟨h2,h3,h4,h5⟩ := hg h0
    simpa only [volumeRate,Mix.b,Side.p,h2,h3,h4,h5,volumeMean] using h1.le
  · filter_upwards [g.realize] with t hg
    intro hs
    obtain ⟨h0,_,h1,_⟩ := ht t (hw hs)
    rw [slack,(Bins.Matches.eq (hg h0) _ _ _).1]
    exact h1.le
  filter_upwards [g.realize] with t hg
  intro hs
  obtain ⟨h0,_,_,h1⟩ := ht t (hw hs)
  obtain ⟨h2,h3,h4,h5⟩ := hg h0
  simpa only [X,Mix.x,Side.p,h2,h3,h4,h5,net,blend] using h1.le

theorem supply (s : Bins.End u x m E) :
    ∃ k d y, 0 < k ∧ 0 < y ∧ Supply x k d y := by
  have hh : 0 < B m := by linarith only [s.volume]
  obtain ⟨c,ht⟩ := Choice.turn_exists s.cl.legal hh s.zero
  obtain ⟨p,a,b,L,r,e,hp,ha,hb,_,g,hz,_⟩ := centered s.cl.legal s.zero ht
  have hi := center g.rad c
  have h := g.twin _ hi
  have hv : 0 < volumeMean p a b c := by
    obtain ⟨h0,h1⟩ := g.used _ hi
    exact add_pos (mul_pos (g.floor.trans h0) (pow_pos h.apos _))
      (mul_pos (g.floor.trans h1) (pow_pos h.bpos _))
  let y := volumeMean p a b c / 4
  have hy := show 0 < y by unfold y;positivity
  obtain ⟨W,_,hc⟩ := chord_cap h.apos h.bpos
  refine ⟨slope (a c) (b c),offset0 (a c) (slope (a c) (b c)),y,
    slope_pos h.apos h.bpos,hy,?_⟩
  intro ρ hr
  obtain ⟨I,hl,hu,h1,h2,h3⟩ := choose_cell hp ha hb g hz hy
    (by unfold y;linarith only [hv]) W hr
  have hs : I.dom ⊆ unit.dom := Ioc_subset_Ioc hl.le hu
  refine ⟨I,hl,hu,fun H hH hH' => ?_⟩
  filter_upwards [enough_abs s hs hy h1,residual_moment s hs hr h2 hc,
    long_band s.cl.rate (fun n => (s.pair n).bounded) s.cl.legal.x hs hy hH hH' h3]
    with n hn hk hj
  exact ⟨hn,hk,hj⟩

end Impact.Rate

