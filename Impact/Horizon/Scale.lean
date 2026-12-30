import Impact.Nonattainment

/-!
A time change for the actual nested integral. All admissibility statements
use continuity and exact balance only on the indicated closed interval.
-/

noncomputable section
open Set MeasureTheory
namespace Impact.Horizon
open Ritter

def roundTrip (T : ℝ) (v : ℝ → ℝ) :=
  ContinuousOn v (Icc 0 T) ∧ (∫ t in (0:ℝ)..T, v t) = 0

def active (T : ℝ) (v : ℝ → ℝ) := ∃ t ∈ Icc 0 T, v t ≠ 0

def square (T : ℝ) (v : ℝ → ℝ) := ∫ t in (0:ℝ)..T, v t ^ 2

def gross (T : ℝ) (v : ℝ → ℝ) := ∫ t in (0:ℝ)..T, |v t|

def past (v : ℝ → ℝ) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, (t-u)^(-(1:ℝ)/4) *
    (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))

def response (T : ℝ) (v : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..T, v t * past v t

def total (T κ η σ : ℝ) (v : ℝ → ℝ) :=
  κ * response T v + η * square T v + σ * gross T v

def short (T : ℝ) (v : ℝ → ℝ) (t : ℝ) := v (T*t)
def long (T : ℝ) (v : ℝ → ℝ) (t : ℝ) := v (t/T)

def tilt (T κ : ℝ) := κ * T^(3/4:ℝ)
def cutoff (T κ : ℝ) := tilt T κ * threshold

variable {T κ : ℝ} {v : ℝ → ℝ}

theorem tilt_pos (hT : 0 < T) (hk : 0 < κ) : 0 < tilt T κ :=
  mul_pos hk (Real.rpow_pos_of_pos hT _)

theorem cutoff_pos (hT : 0 < T) (hk : 0 < κ) : 0 < cutoff T κ :=
  mul_pos (tilt_pos hT hk) strict_pos

theorem map_unit (hT : 0 < T) : MapsTo (fun t => T*t) (Icc (0:ℝ) 1) (Icc 0 T) :=
  fun _ ht => ⟨mul_nonneg hT.le ht.1,mul_le_of_le_one_right hT.le ht.2⟩

theorem map_time (hT : 0 < T) : MapsTo (fun t => t/T) (Icc (0:ℝ) T) (Icc 0 1) :=
  fun _ ht => ⟨div_nonneg ht.1 hT.le,(div_le_one hT).2 ht.2⟩

theorem shorten (hT : 0 < T) : short T (long T v) = v := by
  ext t
  exact congrArg v (mul_div_cancel_left₀ _ hT.ne')

theorem lengthen (hT : 0 < T) : long T (short T v) = v := by
  ext t
  exact congrArg v (mul_div_cancel₀ _ hT.ne')

theorem change (T : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (∫ z in (0:ℝ)..T*t, f z) = T * ∫ z in (0:ℝ)..t, f (T*z) := by
  simpa only [mul_zero,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=t) f T).symm

theorem unit_change (T : ℝ) (f : ℝ → ℝ) :
    (∫ z in (0:ℝ)..T, f z) = T * ∫ z in (0:ℝ)..1, f (T*z) := by
  simpa only [mul_one] using change T f 1

theorem trips (hT : 0 < T) : roundTrip T v ↔ trip (short T v) := by
  have hc : ContinuousOn v (Icc 0 T) ↔ ContinuousOn (short T v) (Icc 0 1) := by
    constructor
    · intro h
      exact h.comp (continuous_const.mul continuous_id).continuousOn (map_unit hT)
    · intro h
      have k : ContinuousOn (long T (short T v)) (Icc 0 T) :=
        h.comp (continuous_id.div_const _).continuousOn (map_time hT)
      rwa [lengthen hT] at k
  unfold roundTrip trip
  rw [hc,unit_change T v,mul_eq_zero,or_iff_right hT.ne']
  rfl

theorem active_iff (hT : 0 < T) : active T v ↔ nonzero (short T v) := by
  constructor
  · rintro ⟨t,ht,hn⟩
    exact ⟨t/T,map_time hT ht,by simpa only [short,mul_div_cancel₀ _ hT.ne']⟩
  · rintro ⟨t,ht,hn⟩
    exact ⟨T*t,map_unit hT ht,hn⟩

theorem square_eq (T : ℝ) (v : ℝ → ℝ) :
    square T v = T * A (short T v) :=
  unit_change T (fun x => v x ^ 2)

theorem gross_eq (T : ℝ) (v : ℝ → ℝ) :
    gross T v = T * B (short T v) :=
  unit_change T (fun x => |v x|)

theorem positive (hT : 0 < T) (h : roundTrip T v) (hn : active T v) :
    0 < square T v ∧ 0 < gross T v := by
  obtain ⟨ha,hb⟩ := pos ((trips hT).1 h) ((active_iff hT).1 hn)
  rw [square_eq,gross_eq]
  exact ⟨mul_pos hT ha,mul_pos hT hb⟩

theorem past_eq (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    past v (T*t) = T^(3/4:ℝ) * past (short T v) t := by
  have e : T^(3/4:ℝ) = T * T^(-(1:ℝ)/4) := by
    rw [show (3/4:ℝ) = 1+(-(1:ℝ)/4) by norm_num,Real.rpow_add hT,Real.rpow_one]
  unfold past
  rw [change,e,mul_assoc,← intervalIntegral.integral_const_mul (T^(-(1:ℝ)/4))]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  dsimp only [short]
  rw [uIcc_of_le ht] at hz
  rw [← mul_sub,Real.mul_rpow hT.le (sub_nonneg.2 hz.2),mul_assoc]

theorem response_eq (hT : 0 < T) (v : ℝ → ℝ) :
    response T v = T * (T^(3/4:ℝ) * triangle (short T v)) := by
  unfold response triangle
  rw [unit_change,← intervalIntegral.integral_const_mul (T^(3/4:ℝ))]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le zero_le_one] at hz
  dsimp only
  rw [past_eq hT hz.1,mul_left_comm]
  rfl

theorem total_eq (hT : 0 < T) (κ η σ : ℝ) (v : ℝ → ℝ) :
    total T κ η σ v = T * (tilt T κ * triangle (short T v) +
      η * A (short T v) + σ * B (short T v)) := by
  rw [total,response_eq hT,square_eq,gross_eq,tilt]
  ring

end Impact.Horizon

