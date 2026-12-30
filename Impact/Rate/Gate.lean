import Impact.Rate.Neutral
/-! Average only inside individual blocks. A continuous gate vanishes
when the window gets too close to a boundary. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {M : ℕ} {z : Fin M → ℝ} {v : ℝ → ℝ} {t r C : ℝ}

def gate (z : Fin M → ℝ) (r t : ℝ) :=
  ∏ i, (1-Moving.cut (z i) (4*r) t)

def polish (z : Fin M → ℝ) (v : ℝ → ℝ) (r t : ℝ) :=
  gate z r t * middle (clipTo unit v) r t

theorem gate_cont (z : Fin M → ℝ) (r : ℝ) : Continuous (gate z r) := by
  apply continuous_finset_prod
  intro i _
  unfold Moving.cut
  fun_prop

theorem gate_nn (z : Fin M → ℝ) (r t : ℝ) : 0 ≤ gate z r t :=
  Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr (cut_le _ _ _))

theorem gate_le (z : Fin M → ℝ) (r t : ℝ) : gate z r t ≤ 1 :=
  Finset.prod_le_one (fun _ _ => sub_nonneg.mpr (cut_le _ _ _))
    (fun _ _ => sub_le_self _ (cut_nn _ _ _))

theorem gate_clear (hr : 0 < r) (hg : gate z r t ≠ 0) : avoids z r (t-r/2) := by
  intro i hi
  have he : t ∈ win (z i) (4*r/4) := by
    rw [win_iff,abs_lt]
    constructor <;> linarith [hi.1,hi.2]
  exact hg (Finset.prod_eq_zero (Finset.mem_univ i)
    (sub_eq_zero.mpr (cut_in (by positivity) he).symm))

theorem gate_limit (z : Fin M → ℝ) :
    ∀ᵐ t ∂μ, ∀ᶠ n in atTop, gate z (step n) t = 1 := by
  have hi : ∀ᵐ t ∂μ, ∀ i, t ≠ z i := by
    apply ae_all_iff.mpr
    intro i
    apply ae_restrict_of_ae
    rw [ae_iff];simp
  filter_upwards [hi] with t ht
  have he : ∀ᶠ n in atTop, ∀ i, 4*step n/2 < |t-z i| := by
    apply eventually_all.mpr
    intro i
    have hh : Tendsto (fun n => 4*step n/2) atTop (𝓝 0) := by
      simpa using (step_lim.const_mul 4).div_const 2
    exact hh.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (ht i))))
  filter_upwards [he] with n hn
  apply Finset.prod_eq_one
  intro i _
  rw [cut_off (mul_pos (by norm_num) (step_pos n))
    (fun h => (hn i).not_ge (win_iff.mp h).le),sub_zero]

theorem polish_cont (hv : Nice v) (z : Fin M → ℝ) (hr : 0 < r) :
    Continuous (polish z v r) := by
  have h := ((clipped_held hv (I:=unit) Subset.rfl).box_cont hr.le).div_const r
  exact (gate_cont z r).mul (h.comp (continuous_id.sub continuous_const))

theorem polish_dom (hv : Relax.Field C v) (z : Fin M → ℝ) :
    Dominated v (fun n => polish z v (step n)) (fun _ => C) := by
  have hh := clipped_held (show Nice v from ⟨_,hv⟩) (I:=unit) Subset.rfl
  refine ⟨nice_sq (Nice.const _),fun n =>
    FiniteRate.of_cont (polish_cont ⟨_,hv⟩ z (step_pos n)).continuousOn,?_,?_⟩
  · intro n t
    rw [polish,abs_mul,abs_of_nonneg (gate_nn _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gate_le _ _ _)).trans
      (avg_bound (bounded_clip hv unit) (step_pos n) _)
  filter_upwards [ae_restrict_of_ae (points hh.ig),hold_eq v,gate_limit z] with t ht he hg
  rw [he] at ht
  have hp : Tendsto step atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_lim,Eventually.of_forall step_pos⟩
  apply (ht.comp hp).congr'
  filter_upwards [hg] with n hn
  rw [Function.comp_apply,polish,hn,one_mul]

end Impact.Rate

