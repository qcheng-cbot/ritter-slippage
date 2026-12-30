import Impact.Horizon.Scale

/-! Two independent coordinates. The second, q, is Ritter's normalized
quotient for a fixed shape. The first can be set arbitrarily by dilation. -/

noncomputable section
open Set MeasureTheory
namespace Impact.Horizon
open Ritter

def coordinates (T r q : ℝ) (v : ℝ → ℝ) : Prop :=
  roundTrip T v ∧ active T v ∧ square T v = r^2 * gross T v ∧
    response T v = -(T^(3/4:ℝ)) * q * r * gross T v

def average (T κ η σ : ℝ) (v : ℝ → ℝ) := total T κ η σ v / gross T v

variable {T κ r q : ℝ} {v : ℝ → ℝ}

theorem coord_of_shape (hT : 0 < T) (ht : trip (short T v))
    (hn : nonzero (short T v))
    (ha : A (short T v) = r^2 * B (short T v))
    (hi : triangle (short T v) = -q * r * B (short T v)) :
    coordinates T r q v := by
  refine ⟨(trips hT).2 ht,(active_iff hT).2 hn,?_,?_⟩
  · rw [square_eq,gross_eq,ha]
    ring
  · rw [response_eq hT,gross_eq,hi]
    ring

theorem describe (hT : 0 < T) (ht : roundTrip T v) (hn : active T v) :
    ∃ r q, 0 < r ∧ q ∈ quotients ∧ coordinates T r q v := by
  have h := (trips hT).1 ht
  have h0 := (active_iff hT).1 hn
  obtain ⟨ha,hb⟩ := pos h h0
  let u := short T v
  let a := Real.sqrt (A u)
  let b := Real.sqrt (B u)
  have pa : 0 < a := Real.sqrt_pos.2 ha
  have pb : 0 < b := Real.sqrt_pos.2 hb
  have ea : a^2 = A u := Real.sq_sqrt ha.le
  have eb : b^2 = B u := Real.sq_sqrt hb.le
  refine ⟨a/b,-triangle u/(a*b),div_pos pa pb,⟨u,h,h0,rfl⟩,coord_of_shape hT h h0 ?_ ?_⟩
  · change A u = (a/b)^2 * B u
    rw [← ea,← eb]
    field_simp
  · change triangle u = -(-triangle u/(a*b)) * (a/b) * B u
    rw [← eb]
    field_simp

theorem realize (hT : 0 < T) (hr : 0 < r) (hq : q ∈ quotients) :
    ∃ v, coordinates T r q v := by
  obtain ⟨u,h,h0,rfl⟩ := hq
  obtain ⟨ha,hb⟩ := pos h h0
  let a := Real.sqrt (A u)
  let b := Real.sqrt (B u)
  let k := r*b/a
  have pa : 0 < a := Real.sqrt_pos.2 ha
  have pb : 0 < b := Real.sqrt_pos.2 hb
  have pk : 0 < k := div_pos (mul_pos hr pb) pa
  have ea : a^2 = A u := Real.sq_sqrt ha.le
  have eb : b^2 = B u := Real.sq_sqrt hb.le
  have hn : nonzero (dilate k u) := by
    obtain ⟨t,ht,hs⟩ := h0
    exact ⟨t,ht,mul_ne_zero (pow_ne_zero _ pk.ne') hs⟩
  refine ⟨long T (dilate k u), coord_of_shape hT ?_ ?_ ?_ ?_⟩
  · rw [shorten hT]
    exact trip_mul h k
  · rwa [shorten hT]
  · rw [shorten hT,A_mul,B_mul,← ea,← eb]
    unfold k
    field_simp
  · rw [shorten hT,triangle_mul pk.le,B_mul]
    change k^3 * triangle u = -(-triangle u/(a*b)) * r * (k^2 * B u)
    rw [← eb]
    unfold k
    field_simp

theorem average_of (hT : 0 < T) (h : coordinates T r q v) (κ η σ : ℝ) :
    average T κ η σ v = η*r^2 - tilt T κ*q*r + σ := by
  have hb := (positive hT h.1 h.2.1).2
  apply (div_eq_iff hb.ne').2
  rw [total,h.2.2.1,h.2.2.2,tilt]
  ring

theorem close_to {x : ℝ} (h : x < 2*threshold) : ∃ q ∈ quotients, x < q := by
  by_contra! hn
  exact h.not_ge (xi_lub.2 hn)

end Impact.Horizon

