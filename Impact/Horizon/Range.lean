import Impact.Horizon.Curve

/-! Exact range of cost per unit of gross volume on a nonzero round trip. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Horizon
open Ritter

def values (T κ η σ : ℝ) : Set ℝ :=
  {x | ∃ v, roundTrip T v ∧ active T v ∧ x = average T κ η σ v}

def safe (T κ η σ : ℝ) : Prop :=
  ∀ v, roundTrip T v → 0 ≤ total T κ η σ v

variable {T κ η σ x : ℝ} {v : ℝ → ℝ}

theorem choose_shape (hT : 0 < T) (hk : 0 < κ) (hη : 0 < η)
    (hx : floorCost T κ η σ < x) :
    ∃ q ∈ quotients, 0 < tilt T κ*q/2 ∧ η * (σ-x) < (tilt T κ*q/2)^2 := by
  have ht := tilt_pos hT hk
  have hd := cutoff_pos hT hk
  let b := Real.sqrt (η*(σ-x))
  have hb : b < cutoff T κ := by
    apply (Real.sqrt_lt' hd).2
    unfold floorCost at hx
    have := (lt_div_iff₀ hη).1 (show σ-x < cutoff T κ ^ 2 / η by linarith only [hx])
    linarith only [this]
  have hr : 2*b / tilt T κ < 2*threshold := by
    apply (div_lt_iff₀ ht).2
    unfold cutoff at hb
    linarith only [hb]
  obtain ⟨q,hq,h⟩ := close_to hr
  have hq' : b < tilt T κ*q/2 := by linarith only [(div_lt_iff₀ ht).1 h]
  have hp : 0 < tilt T κ*q/2 := (Real.sqrt_nonneg _).trans_lt hq'
  exact ⟨q,hq,hp,(Real.sqrt_lt' hp).1 hq'⟩

theorem hit_price (hT : 0 < T) (hk : 0 < κ) (hη : 0 < η)
    (hx : floorCost T κ η σ < x) : x ∈ values T κ η σ := by
  obtain ⟨q,hq,hq0,hq'⟩ := choose_shape hT hk hη hx
  let d := tilt T κ*q/2
  let b := Real.sqrt (d^2 - η*(σ-x))
  have hb : b^2 = d^2 - η*(σ-x) := Real.sq_sqrt (sub_nonneg.2 hq'.le)
  let r := (d+b)/η
  have hr : 0 < r := div_pos (add_pos_of_pos_of_nonneg hq0 (Real.sqrt_nonneg _)) hη
  obtain ⟨v,hv⟩ := realize hT hr hq
  refine ⟨v,hv.1,hv.2.1,?_⟩
  rw [average_of hT hv,show tilt T κ*q = 2*d by unfold d;ring]
  unfold r
  field_simp
  linarith only [hb]

/-- Greater cost is always possible. The infimum is unattained. -/
theorem all_prices (hT : 0 < T) (hk : 0 < κ) (hη : 0 < η) (σ : ℝ) :
    values T κ η σ = Ioi (floorCost T κ η σ) := by
  ext x
  constructor
  · rintro ⟨v,h,hn,rfl⟩
    exact strict_cost hT hk hη h hn σ
  · exact hit_price hT hk hη

theorem zero_of_inactive (hT : 0 < T) (hn : ¬active T v) (κ η σ : ℝ) :
    total T κ η σ v = 0 := by
  obtain ⟨hi,ha,hb⟩ := zero_case (mt (active_iff hT).2 hn)
  rw [total_eq hT,hi,ha,hb]
  ring

theorem price_pos {b c : ℝ} (h : 0 < c/b) (hb : 0 < b) : 0 < c := by
  simpa only [zero_mul] using (lt_div_iff₀ hb).1 h

theorem test (hT : 0 < T) (hk : 0 < κ) (hη : 0 < η) (σ : ℝ) :
    safe T κ η σ ↔ cutoff T κ ^ 2 ≤ η * σ := by
  have iff : 0 ≤ floorCost T κ η σ ↔ cutoff T κ ^ 2 ≤ η * σ := by
    rw [floorCost,sub_nonneg,div_le_iff₀ hη,mul_comm σ]
  rw [← iff]
  constructor
  · intro h
    by_contra! ht
    have hy : floorCost T κ η σ < floorCost T κ η σ / 2 := by linarith
    obtain ⟨v,hv,hn,he⟩ := hit_price hT hk hη hy
    exact (show 0 ≤ floorCost T κ η σ / 2 by
      rw [he]
      exact div_nonneg (h v hv) (positive hT hv hn).2.le).not_gt (by linarith)
  · intro h v hv
    by_cases hn : active T v
    · exact (price_pos (h.trans_lt (strict_cost hT hk hη hv hn σ))
        (positive hT hv hn).2).le
    · exact (zero_of_inactive hT hn κ η σ).ge

theorem strictly_safe (hT : 0 < T) (hk : 0 < κ) (hη : 0 < η)
    (hs : safe T κ η σ) (h : roundTrip T v) (hn : active T v) :
    0 < total T κ η σ v := by
  have hf : 0 ≤ floorCost T κ η σ := by
    rw [floorCost,sub_nonneg,div_le_iff₀ hη,mul_comm σ]
    exact (test hT hk hη σ).1 hs
  exact price_pos (hf.trans_lt (strict_cost hT hk hη h hn σ))
    (positive hT h hn).2

theorem common (hT : 0 < T) (hk : 0 < κ) (s : ℝ) :
    safe T κ s s ↔ cutoff T κ ≤ s := by
  by_cases hs : 0 < s
  · rw [test hT hk hs,← sq,(sq_le_sq₀ (cutoff_pos hT hk).le hs.le)]
  have h := le_of_not_gt hs
  have h0 := cutoff_pos hT hk
  refine iff_of_false ?_ (by linarith)
  intro hn
  have hu : safe T κ 1 0 := by
    intro v hv
    by_cases ha : active T v
    · obtain ⟨a,b⟩ := positive hT hv ha
      have ht := hn v hv
      unfold total at ht ⊢
      linarith only [ht,a,mul_nonpos_of_nonpos_of_nonneg h a.le,
        mul_nonpos_of_nonpos_of_nonneg h b.le]
    · exact (zero_of_inactive hT ha κ 1 0).ge
  have := (test hT hk zero_lt_one 0).1 hu
  linarith only [this,pow_pos h0 2]

theorem profitable (hT : 0 < T) (hk : 0 < κ) (hη : 0 < η) (σ : ℝ) :
    (∃ v, roundTrip T v ∧ total T κ η σ v < 0) ↔ η * σ < cutoff T κ ^ 2 := by
  rw [← not_le,← test hT hk hη, safe]
  push Not
  rfl

end Impact.Horizon

