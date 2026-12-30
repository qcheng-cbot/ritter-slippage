import Impact.Weave.Primitive
/-! Both first-order fields of an optimal bounded mixture have integrable derivatives. -/
noncomputable section
namespace Impact.Weave
open Mesh Strict Phase Relax MeasureTheory Set Topology Filter
variable {m : ℝ → Mix} {f g : ℝ → ℝ} {n : ℕ} {h : ℝ} {K : ℝ → ℝ → ℝ → ℝ}

theorem cost_zero : Tendsto (fun k => 14400 * rad (dy k)) atTop (𝓝 0) := by
  have ht : Tendsto dy atTop (𝓝 0) := by
    simpa only [dy,div_pow,one_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have hh : Continuous (fun x : ℝ => 14400 * rad x) := by unfold rad;fun_prop (disch:=norm_num)
  simpa only [Function.comp_def,rad_zero,mul_zero] using (hh.tendsto 0).comp ht

theorem dev (hf : Field 1200 f) (hk : PulseLaw K)
    (hl : ∀ k, load f (2^k) (dy k/2) ≤ fee k)
    (he : ∀ k, ∀ t ∈ Icc (0:ℝ) 1, |g t - coarse K f k t| ≤ 14400*rad (dy k)) :
    Density g (5*10^14) := by
  have h0 : Density (coarse K f 0) 3600 := by simpa [coarse,dy] using hk.base hf
  refine (limit_density (f:=g) h0 (layers hk hl) ?_).weaken (by norm_num)
  intro t ht
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun k => dist_nonneg) _ cost_zero
  intro k
  rw [Real.dist_eq,abs_sub_comm]
  exact he k t ht

theorem densities (hm : Best m) :
    Density (past (Z m)) (5*10^14) ∧ Density (future (X m)) (5*10^14) := by
  constructor
  · exact dev hm.profile.right pulse_ok
      (fun k => (le_add_of_nonneg_left (load_nn _ _ _)).trans (second_pass hm k))
      (fun k _ ht => (frame_close hm.profile.right (dy_step k) ht).1)
  · exact dev hm.profile.left mirror_ok
      (fun k => (le_add_of_nonneg_right (load_nn _ _ _)).trans (second_pass hm k))
      (fun k _ ht => (frame_close hm.profile.left (dy_step k) ht).2)

theorem final_rates (hm : Best m) : Rates m (fun _ => 2*10^15) := by
  have h := densities hm
  refine ⟨fun {_ _} hn => from_density h.1 h.2 (by norm_num) (by norm_num) ?_,
    fun {_} _ => by norm_num⟩
  intro t ht
  simp only [sub_self,abs_zero,and_self]
  exact mul_nonneg (by norm_num) hn.pos.le

theorem accuracy (hm : Best m) (hn : Step n h) :
    0 ≤ err m h ∧ err m h ≤ 2*10^30*h*rad h := by
  refine ⟨(err_est hm hn).1,?_⟩
  have he := (final_rates hm).error hm hn
  unfold cap at he
  linarith only [he]

theorem changes (hm : Best m) (hn : Step n h) :
    variation m (2*n) (h/2) ≤ 4*10^34 := by
  exact ((final_rates hm).variation hm hn).trans (by norm_num)

end Impact.Weave
