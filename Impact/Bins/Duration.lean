import Impact.Bins.Transport
/-! The time tests are ordinary Lebesgue durations even if the input
is only almost everywhere measurable. The two time bands are disjoint. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

variable {v : ℝ → ℝ} {A B e p k ε : ℝ} {C : Cell}

theorem measurable_time (C : Cell) (hv : Measurable v) (A e : ℝ) :
    time C v A e = volume.real (C.dom ∩ {t | band A e (v t)}) := by
  classical
  have hm : MeasurableSet {t | band A e (v t)} :=
    (measurableSet_lt measurable_const hv).inter
      (measurableSet_lt (continuous_abs.measurable.comp (hv.sub measurable_const)) measurable_const)
  have ht : (fun t => mark A e (v t)) = {t | band A e (v t)}.indicator (fun _ => (1:ℝ)) := by
    ext t
    by_cases h : band A e (v t) <;> simp [mark,Set.indicator,h]
  unfold time Cell.mass
  rw [ht,setIntegral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

theorem duration (hv : Sq v) (hc : C.dom ⊆ unit.dom) (A e : ℝ) :
    time C v A e = volume.real (C.dom ∩ {t | band A e (v t)}) := by
  let w := hv.1.mk v
  have hw : Measurable w := hv.1.measurable_mk
  have he : v =ᵐ[μ] w := hv.1.ae_eq_mk
  have hf : (C.dom ∩ {t | band A e (v t)} : Set ℝ) =ᶠ[ae volume] (C.dom ∩ {t | band A e (w t)} : Set ℝ) := by
    filter_upwards [(ae_restrict_iff' unit.meas).mp he] with t ht
    apply propext
    change (t ∈ C.dom ∧ band A e (v t)) ↔ (t ∈ C.dom ∧ band A e (w t))
    exact and_congr_right (fun hx => by rw [ht (hc hx)])
  rw [measureReal_congr hf,←measurable_time _ hw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' unit.meas).mp he),ae_restrict_mem C.meas]
    with t ht hx
  rw [ht (hc hx)]

theorem mark_sep (A B e y : ℝ) : mark A e y + mark B e (-y) ≤ 1 := by
  unfold mark
  split
  next h =>
    split
    next h' => linarith only [h.1,h'.1]
    norm_num
  split <;> norm_num

theorem spent_time (hv : Sq v) (hc : C.dom ⊆ unit.dom) (A B e : ℝ) :
    time C v A e + time C (-v) B e ≤ C.len := by
  have hi (w : ℝ → ℝ) (hw : Sq w) (A : ℝ) : IntegrableOn (fun t => mark A e (w t)) C.dom := by
    have hh : IntegrableOn (fun t => mark A e (w t)) unit.dom :=
      (mark_ig hw.1.measurable_mk A e).congr (hw.1.ae_eq_mk.symm.mono
        (fun _ h => congrArg (mark A e) h))
    exact hh.mono_set hc
  have h1 := hi v hv A
  have h2 := hi (-v) hv.neg B
  have hh := integral_mono (h1.add h2) (C.intg (continuous_const (y:=(1:ℝ))))
    (fun t => mark_sep A B e (v t))
  unfold time Cell.mass
  rw [←integral_add h1 h2]
  exact hh.trans_eq ((C.mass_const 1).trans (mul_one _))

theorem Together.bounds (h : Together C v k A B e p) (hv : Sq v) (hc : C.dom ⊆ unit.dom) :
    |time C v (k*A) e / C.len - p| < e ∧
    |time C (-v) (k*B) e / C.len - (1-p)| < e ∧
    C.len*(1-2*e) < time C v (k*A) e + time C (-v) (k*B) e := by
  have ht := spent_time hv hc (k*A) (k*B) e
  have hh := h.1
  have hg := h.2
  rw [abs_lt,abs_lt]
  have hp := C.pos
  constructor
  · constructor <;> field_simp <;> linarith only [ht,hh,hg]
  constructor
  · constructor <;> field_simp <;> linarith only [ht,hh,hg]
  linarith only [hh,hg]

end Impact.Bins

