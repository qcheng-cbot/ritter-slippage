import Impact.Bins.Site
/-! Every cluster along the fixed ultrafilter supplies the desired
shape and a window that can be divided into any finite number of bins. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate
open Phase Moving

variable {u x : ℕ → ℝ → ℝ} {m : ℝ → Mix} {E : ℝ → ℝ} {ε : ℝ}

theorem End.ready (hs : End u x m E) (hε : 0 < ε) :
    ∃ c R A B e p : ℝ, Shape ε A B e p ∧ 0 < R ∧ win c R ⊆ unit.dom ∧
      ∀ C : Cell, C.dom ⊆ win c R → ∀ᶠ n in tailFilter, Together C (u n) 1 A B e p := by
  have hh : 0 < B m := by linarith only [hs.volume]
  obtain ⟨c,ht⟩ := Choice.turn_exists hs.cl.legal hh hs.zero
  obtain ⟨p,a,b,L,r,d,hp,ha,hb,_,h,hc,_⟩ := centered hs.cl.legal hs.zero ht
  have hi := center h.rad c
  have hv := h.twin _ hi
  have hq := Whole.optimal_q hs.cl.legal hh hs.zero (h.inside hi)
  obtain ⟨hp0,hp1⟩ := h.used _ hi
  have hx : p c*a c^2=(1-p c)*b c^2 := sub_eq_zero.mp hc
  obtain ⟨e,he⟩ := profile hε (pow_pos hv.apos 2) (pow_pos hv.bpos 2)
    (h.floor.trans hp0) (h.floor.trans hp1) (Whole.dichotomy hv hq) hx
  obtain ⟨R,hR,hu,hw⟩ := hs.window hp ha hb h he.width he.small
  refine ⟨c,R,_,_,_,_,⟨he,Whole.cutoff hv hq,?_⟩,hR,hu,?_⟩
  · rw [← mul_pow,Real.sqrt_sq (mul_pos hv.apos hv.bpos).le]
    linarith only [hv.relation]
  intro C hC
  simpa only [Together,one_mul] using hw C hC

theorem End.bins (hs : End u x m E) (hε : 0 < ε) (N : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in tailFilter, Site (u n) 1 N ε η := by
  obtain ⟨l,R,A,B,e,p,hh,hR,hu,hw⟩ := hs.ready hε
  obtain ⟨h,hp,h0,h1,h2,h3⟩ := fill hε hR hu N
  have hd : 0 < min h (min A (min B (min (p-e) (1-p-e)))) :=
    lt_min hp (lt_min hh.buy (lt_min hh.sell (lt_min hh.freq hh.other)))
  obtain ⟨η,hη,hg⟩ := exists_between hd
  simp only [lt_min_iff] at hg
  obtain ⟨hf,ha,hb,hq,hs'⟩ := hg
  have hk := eventually_all.mpr fun i : Fin N => hw _ (h3 i)
  exact ⟨η,hη,hk.mono fun n hn =>
    ⟨l,h,hp,A,B,e,p,h0,h1,h2,hf,ha,hb,hq,hs',hh,hn⟩⟩

theorem End.finite (hs : End u x m E) (hε : 0 < ε) (N : ℕ) :
    ∀ᶠ n in tailFilter, Site (u n) 1 N ε (step n) := by
  obtain ⟨η,hη,h⟩ := hs.bins hε N
  have ht : Tendsto step tailFilter (𝓝 0) := step_lim.mono_left (Ultrafilter.of_le _)
  filter_upwards [h,ht.eventually (gt_mem_nhds hη)] with n hn ht'
  exact hn.mono (le_of_lt ht')

end Impact.Bins

