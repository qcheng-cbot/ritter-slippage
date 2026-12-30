import Impact.Horizon.Coordinates

/-! Sharp average cost at a specified positive speed ratio. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Horizon
open Ritter

def curve (T κ η σ r : ℝ) := η*r^2 - 2*cutoff T κ*r + σ
def floorCost (T κ η σ : ℝ) := σ - (cutoff T κ)^2/η

variable {T κ η σ r q : ℝ} {v : ℝ → ℝ}

theorem strict_curve (hT : 0 < T) (hk : 0 < κ) (hr : 0 < r)
    (h : roundTrip T v) (hn : active T v) (he : square T v = r^2 * gross T v) :
    curve T κ η σ r < average T κ η σ v := by
  obtain ⟨a,q,ha,hq,hh⟩ := describe hT h hn
  have hb := (positive hT h hn).2
  have eq : a^2 = r^2 := mul_right_cancel₀ hb.ne' (hh.2.2.1.symm.trans he)
  have hh' : a = r := (sq_eq_sq₀ ha.le hr.le).1 eq
  subst a
  rw [average_of hT hh,curve,cutoff]
  have hw := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (strict_quotient hq) (tilt_pos hT hk)) hr
  linarith only [hw]

theorem approach_curve (hT : 0 < T) (hk : 0 < κ) (hr : 0 < r)
    {x : ℝ} (hx : curve T κ η σ r < x) :
    ∃ v, roundTrip T v ∧ active T v ∧ square T v = r^2 * gross T v ∧
      average T κ η σ v < x := by
  have hp := mul_pos (tilt_pos hT hk) hr
  have h1 : (η*r^2+σ-x) / (tilt T κ*r) < 2*threshold := by
    apply (div_lt_iff₀ hp).2
    unfold curve cutoff at hx
    linarith only [hx]
  obtain ⟨q,hq,h⟩ := close_to h1
  obtain ⟨v,hv⟩ := realize hT hr hq
  refine ⟨v,hv.1,hv.2.1,hv.2.2.1,?_⟩
  rw [average_of hT hv]
  linarith only [(div_lt_iff₀ hp).1 h]

theorem sharp (hT : 0 < T) (hk : 0 < κ) (hr : 0 < r) (η σ : ℝ) :
    IsGLB {x | ∃ v, roundTrip T v ∧ active T v ∧ square T v = r^2 * gross T v ∧
      x = average T κ η σ v} (curve T κ η σ r) := by
  constructor
  · rintro _ ⟨v,h,hn,e,rfl⟩
    exact (strict_curve hT hk hr h hn e).le
  · intro y hy
    by_contra! hn
    obtain ⟨v,h,h0,he,ha⟩ := approach_curve hT hk hr hn
    exact ha.not_ge (hy (show average T κ η σ v ∈
      {x | ∃ u, roundTrip T u ∧ active T u ∧ square T u = r^2 * gross T u ∧
         x = average T κ η σ u} from ⟨v,h,h0,he,rfl⟩))

theorem complete_square (hη : 0 < η) (T κ σ r : ℝ) :
    curve T κ η σ r = floorCost T κ η σ + η * (r - cutoff T κ/η)^2 := by
  unfold curve floorCost
  field_simp
  ring

theorem active_ratio (hT : 0 < T) (h : roundTrip T v) (hn : active T v) :
    0 < Real.sqrt (square T v / gross T v) ∧
    square T v = Real.sqrt (square T v / gross T v)^2 * gross T v := by
  obtain ⟨a,b⟩ := positive hT h hn
  have e := div_pos a b
  exact ⟨Real.sqrt_pos.2 e,by rw [Real.sq_sqrt e.le,div_mul_cancel₀ _ b.ne']⟩

theorem stability (hT : 0 < T) (hk : 0 < κ) (hη : 0 < η)
    (h : roundTrip T v) (hn : active T v) (σ : ℝ) :
    floorCost T κ η σ + η * (Real.sqrt (square T v / gross T v) -
      cutoff T κ / η)^2 < average T κ η σ v := by
  obtain ⟨hr,he⟩ := active_ratio hT h hn
  rw [← complete_square hη]
  exact strict_curve hT hk hr h hn he

theorem strict_cost (hT : 0 < T) (hk : 0 < κ) (hη : 0 < η)
    (h : roundTrip T v) (hn : active T v) (σ : ℝ) :
    floorCost T κ η σ < average T κ η σ v :=
  lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hη.le (sq_nonneg _)))
    (stability hT hk hη h hn σ)

end Impact.Horizon

