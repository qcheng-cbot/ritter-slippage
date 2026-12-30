import Impact.Rate.Separation
/-! Uniformity in the endpoints of a moving integral for bounded
strategies. Only convergence against fixed indicators is used. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def prim (v : ℝ → ℝ) (t : ℝ) := ∫ s in (-1:ℝ)..t, v s
def defect (I : Cell) (x f : ℝ → ℝ) := clipTo I (fun t => x t - f t)

variable {v f : ℝ → ℝ} {x : ℕ → ℝ → ℝ} {I : Cell} {C D t b ε : ℝ}

theorem prim_sub (hv : Nice v) (s t : ℝ) :
    prim v t - prim v s = ∫ y in s..t, v y := by
  unfold prim
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals (hv.ii (-1) s) (hv.ii s t)).symm

theorem prim_lip (hv : Relax.Field C v) (s t : ℝ) :
    |prim v t - prim v s| ≤ C*|t-s| := by
  rw [prim_sub ⟨_,hv⟩,←Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y _ => by rw [Real.norm_eq_abs];exact hv.bound y)

theorem prim_lim (h : Trace x f) (hi : I.dom ⊆ unit.dom) (ht : -1 ≤ t) :
    Tendsto (fun n => prim (defect I (x n) f) t) tailFilter (𝓝 0) := by
  let S := Ioc (-1) t ∩ I.dom
  have hs : MeasurableSet S := measurableSet_Ioc.inter I.meas
  have hu : S ⊆ unit.dom := inter_subset_right.trans hi
  have he (n : ℕ) : prim (defect I (x n) f) t =
      (∫ u in S, x n u ∂μ) - (∫ u in S, f u ∂μ) := by
    rw [←integral_sub (h.terms n).integrableOn h.ig.integrableOn,
      μ,Measure.restrict_restrict_of_subset hu,prim,intervalIntegral.integral_of_le ht,
      defect,clipTo,setIntegral_indicator I.meas]
  simp only [he]
  simpa using (h.lim S hs).sub_const (∫ u in S, f u ∂μ)

theorem prim_uniform (h : Trace x f) (hx : ∀ n, Relax.Field C (x n)) (hf : Relax.Field D f)
    (hi : I.dom ⊆ unit.dom) (he : 0 < ε) :
    ∀ᶠ n in tailFilter, ∀ t ∈ Icc (-1:ℝ) 2, |prim (defect I (x n) f) t| ≤ ε := by
  let P := fun p : ℕ × ℝ => |prim (defect I (x p.1) f) p.2| ≤ ε
  have hh : ∀ t ∈ Icc (-1:ℝ) 2, ∀ᶠ p in tailFilter ×ˢ 𝓝 t, P p := by
    intro t ht
    have h0 : ∀ᶠ n in tailFilter, |prim (defect I (x n) f) t| < ε/2 := by
      have hh := (prim_lim h hi ht.1).abs
      rw [abs_zero] at hh
      exact hh.eventually (gt_mem_nhds (half_pos he))
    have h1 : ∀ᶠ s in 𝓝 t, (C+D)*|s-t| < ε/2 :=
      (show Continuous (fun s : ℝ => (C+D)*|s-t|) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using half_pos he))
    filter_upwards [prod_mem_prod h0 h1] with p hp
    obtain ⟨h2,h3⟩ := hp
    change |prim (defect I (x p.1) f) t| < ε/2 at h2
    change (C+D)*|p.2-t| < ε/2 at h3
    have hv : Relax.Field (C+D) (defect I (x p.1) f) :=
      bounded_clip ((hx p.1).sub hf) _
    unfold P
    linarith only [h2,h3,prim_lip hv t p.2,
      abs_sub_abs_le_abs_sub (prim (defect I (x p.1) f) p.2) (prim (defect I (x p.1) f) t)]
  have ht : ∀ᶠ p in tailFilter ×ˢ 𝓝ˢ (Icc (-1:ℝ) 2), P p :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall hh
  exact ht.curry.mono fun n hn => hn.self_of_nhdsSet

end Impact.Rate

