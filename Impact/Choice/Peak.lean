import Impact.Choice.Layers
/-! At a nonzero global inventory extremum the one-way conclusion
contradicts balance, without assuming that a rate is continuous. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

open Strict Moving

variable {x z : ℝ → ℝ} {c y t : ℝ}

theorem stock_neg (x : ℝ → ℝ) (t : ℝ) : stock (-x) t = -stock x t :=
  intervalIntegral.integral_neg

theorem future_neg (x : ℝ → ℝ) (t : ℝ) : future (-x) t = -future x t := by
  simp only [future,Cell.mass,Pi.neg_apply,mul_neg,integral_neg]

theorem Nice.neg (hx : Nice x) : Nice (-x) := by
  obtain ⟨M,h⟩ := hx
  exact ⟨M,h.meas.neg,fun t => by rw [Pi.neg_apply,abs_neg];exact h.bound t⟩

theorem mass_neg (x : ℝ → ℝ) (hb : unit.mass x = 0) : unit.mass (-x) = 0 := by
  unfold Cell.mass at *
  simp only [Pi.neg_apply,integral_neg,hb,neg_zero]

theorem OneWay.neg (h : OneWay x c) : OneWay (-x) c := by
  obtain ⟨r,m,hr,hm,hw,hh⟩ := h
  refine ⟨r,m,hr,hm,hw,?_⟩
  rcases hh with hh|hh
  · right;filter_upwards [hh] with t ht;exact fun hu => neg_le_neg (ht hu)
  left;filter_upwards [hh] with t ht;exact fun hu => le_neg.mpr (ht hu)

theorem no_max (hx : Nice x) (hm : IsMaxOn (stock x) (Icc (0:ℝ) 1) c)
    (hw : OneWay x c) : False := by
  obtain ⟨r,m,hr,hp,hi,hs⟩ := hw
  have h1 : c+r/2 ∈ win c r := ⟨by linarith,by linarith⟩
  have h2 : c-r/2 ∈ win c r := ⟨by linarith,by linarith⟩
  have hu := mul_pos (half_pos hr) hp
  rcases hs with hs|hs
  · have he : (∫ _ in Ioc c (c+r/2), m) ≤ ∫ t in Ioc c (c+r/2), x t := by
      refine integral_mono_ae (integrableOn_const (C:=m) measure_Ioc_lt_top.ne) (hx.ii c (c+r/2)).1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hs] with u h hh
      exact hh ⟨by linarith [h.1],by linarith [h.2]⟩
    rw [hx.stock_delta (by linarith),setIntegral_const,Real.volume_real_Ioc,
      add_sub_cancel_left,max_eq_left (half_pos hr).le,smul_eq_mul] at he
    linarith only [hu,he,show stock x (c+r/2) ≤ stock x c from hm (unit.sub (hi h1))]
  have he : (∫ t in Ioc (c-r/2) c, x t) ≤ ∫ _ in Ioc (c-r/2) c, -m := by
    refine integral_mono_ae (hx.ii (c-r/2) c).1 (integrableOn_const (C:=-m) measure_Ioc_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hs] with u h hh
    exact hh ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [hx.stock_delta (by linarith),setIntegral_const,Real.volume_real_Ioc,
    sub_sub_cancel,max_eq_left (half_pos hr).le,smul_eq_mul] at he
  linarith only [hu,he,show stock x (c-r/2) ≤ stock x c from hm (unit.sub (hi h2))]

def Peak (x : ℝ → ℝ) (c : ℝ) : Prop :=
  0 < stock x c ∧ IsMaxOn (stock x) (Icc (0:ℝ) 1) c

def Turn (x : ℝ → ℝ) (c : ℝ) : Prop :=
  c ∈ Ioo (0:ℝ) 1 ∧ (Peak x c ∨ Peak (-x) c)

theorem Turn.critical (hc : Turn x c) (hx : Nice x) (hb : unit.mass x = 0) :
    future x c ≠ 0 ∧ ¬ OneWay x c := by
  obtain ⟨hi,ha⟩ := hc
  rcases ha with h|h
  · exact ⟨((stock_future hx hb (Ioo_subset_Icc_self hi) h.2).trans_lt
      (neg_neg_of_pos h.1)).ne, no_max hx h.2⟩
  have he := stock_future hx.neg (mass_neg x hb) (Ioo_subset_Icc_self hi) h.2
  rw [future_neg] at he
  exact ⟨fun hz => by linarith only [hz,h.1,he],fun hw => no_max hx.neg h.2 hw.neg⟩

theorem some_peak (hx : Nice x) (hb : unit.mass x = 0) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : 0 < stock x t) : ∃ c ∈ Ioo (0:ℝ) 1, Peak x c := by
  have hh : Continuous (stock x) := intervalIntegral.continuous_primitive hx.ii 0
  obtain ⟨c,hc,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hh.continuousOn
  have he := hs.trans_le (show stock x t ≤ stock x c from hm ht)
  have hu : stock x 1 = 0 := (unit.mass_eq x).symm.trans hb
  refine ⟨c,⟨hc.1.lt_of_ne ?_,hc.2.lt_of_ne ?_⟩,he,hm⟩
  · intro h;rw [←h,stock,intervalIntegral.integral_same] at he;exact he.false
  · intro h;rw [h,hu] at he;exact he.false

end Impact.Choice
