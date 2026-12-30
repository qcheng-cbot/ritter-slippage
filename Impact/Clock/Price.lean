import Impact.Clock.Flux
/-! The optimal marginal bill has a continuous representative. The
pointwise controls realizing it need only be measurable. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice
open Moving

variable {f : ℝ → ℝ} {m : ℝ → Mix} {M t y q L r : ℝ} {w : Mix}

theorem value_at (h : Wins y q r) : H y q r = r*q/2-threshold*r^4 := by
  rw [H]
  linarith only [congrArg (fun x => r*x) h.cubic]

theorem charge (h : Minimum y q w) : price y q w = w.z*q/2-threshold*w.a := by
  have hb : w.buy.d*H y q w.buy.z = w.buy.d*(w.buy.z*q/2-threshold*w.buy.z^4) := by
    rcases eq_or_lt_of_le w.buy.dn with h0|h0
    · rw [←h0,zero_mul,zero_mul]
    rw [value_at (h.buy h0)]
  have hs : w.sell.d*H y q (-w.sell.z) = w.sell.d*((-w.sell.z)*q/2-threshold*(-w.sell.z)^4) := by
    rcases eq_or_lt_of_le w.sell.dn with h0|h0
    · rw [←h0,zero_mul,zero_mul]
    rw [value_at (h.sell h0)]
  rw [price_mix,hb,hs,Mix.z,Mix.a,Side.q,Side.q,Side.e,Side.e]
  ring

theorem lowest (h : Minimum y q w) (ha : w.buy.z ≤ M) (hb : w.sell.z ≤ M) :
    IsLeast (H y q '' Icc (-M) M) (price y q w) := by
  have hm := w.buy.zn.trans ha
  refine ⟨?_,?_⟩
  · by_cases hp : 0 < w.buy.d
    · have he := sub_eq_zero.mp ((mul_eq_zero.mp h.tight.1).resolve_left hp.ne')
      exact ⟨_,⟨(neg_nonpos.mpr hm).trans w.buy.zn,ha⟩,he⟩
    by_cases hn : 0 < w.sell.d
    · have he := sub_eq_zero.mp ((mul_eq_zero.mp h.tight.2.1).resolve_left hn.ne')
      exact ⟨_,⟨neg_le_neg hb,(neg_nonpos.mpr w.sell.zn).trans hm⟩,he⟩
    refine ⟨0,⟨neg_nonpos.mpr hm,hm⟩,?_⟩
    rw [price_mix,le_antisymm (not_lt.mp hp) w.buy.dn,le_antisymm (not_lt.mp hn) w.sell.dn]
    simp [H]
  rintro _ ⟨r,_,rfl⟩;exact h r

def clip (t : ℝ) := min (max t 0) 1
theorem clip_mem (t : ℝ) : clip t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
theorem clip_eq (ht : t ∈ Icc (0:ℝ) 1) : clip t = t := by
  rw [clip,max_eq_left ht.1,min_eq_left ht.2]

theorem extend (hh : ∀ {t u}, t ∈ Icc (0:ℝ) 1 → u ∈ Icc (0:ℝ) 1 →
    |f t-f u| ≤ 3*M*Real.sqrt |u-t|) : Continuous (fun t => f (clip t)) := by
  have ht : Continuous clip := by unfold clip;fun_prop
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hl : Continuous (fun u => 3*M*Real.sqrt |clip t - clip u|) := by fun_prop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ => 0)
    (h:=fun u => 3*M*Real.sqrt |clip t - clip u|) tendsto_const_nhds
  · simpa using hl.tendsto t
  · intro; exact dist_nonneg
  · intro u
    simp only [Real.dist_eq]
    exact hh (clip_mem u) (clip_mem t)

def forward (m : ℝ → Mix) (L t : ℝ) := past (Z m) (clip t)+L
def backward (m : ℝ → Mix) (t : ℝ) := future (X m) (clip t)
def localH (m : ℝ → Mix) (L t r : ℝ) := H (forward m L t) (backward m t) r
def least (m : ℝ → Mix) (L M t : ℝ) := sInf (localH m L t '' Icc (-M) M)
def Proper (m : ℝ → Mix) (L : ℝ) :=
  ∀ᵐ t ∂μ, Minimum (past (Z m) t+L) (future (X m) t) (m t)

theorem cf (hm : Schedule M m) (L : ℝ) : Continuous (forward m L) :=
  (extend (f:=past (Z m)) (fun h k => past_mod hm.z h k)).add continuous_const
theorem cb (hm : Schedule M m) : Continuous (backward m) :=
  extend (f:=future (X m)) (fun h k => future_mod hm.x h k)

theorem ct (hm : Schedule M m) (L : ℝ) : Continuous (least m L M) := by
  apply isCompact_Icc.continuous_sInf (f:=localH m L)
  have hy := (cf hm L).comp (@continuous_fst ℝ ℝ _ _)
  have hq := (cb hm).comp (@continuous_fst ℝ ℝ _ _)
  change Continuous (fun p : ℝ × ℝ => H (forward m L p.1) (backward m p.1) p.2)
  unfold H
  fun_prop

theorem exact_price (hm : Schedule M m) (hl : Proper m L) : least m L M =ᵐ[μ] load m := by
  filter_upwards [hl,ae_restrict_mem unit.meas] with t h ht
  have he : localH m L t = H (past (Z m) t+L) (future (X m) t) := by
    ext;rw [localH,forward,backward,clip_eq (unit.sub ht)]
  rw [least,he,(lowest h (hm.buy.cap t) (hm.sell.cap t)).csInf_eq,charge h]
  rfl

end Impact.Clock
