import Impact.Choice.Turning
/-! A layer formula for the backward field at an inventory extremum.
All layers with height at most one see the entire remaining inventory. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

open Strict Moving

def layer (x : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :=
  if p.2 ≤ G (p.1-c) then x p.1 else 0

variable {x : ℝ → ℝ} {c y t : ℝ}

theorem layer_eq (x : ℝ → ℝ) (t c : ℝ) :
    (fun y => layer x c (t,y)) = (Iic (G (t-c))).indicator (fun _ => x t) := by
  ext y;simp only [layer,indicator,mem_Iic]

theorem stub (a b : ℝ) :
    Integrable ((Iic b).indicator (fun _ => a)) posReal ∧
    (∫ y, (Iic b).indicator (fun _ => a) y ∂posReal) = max b 0 * a := by
  constructor
  · rw [integrable_indicator_iff measurableSet_Iic,IntegrableOn,posReal,Measure.restrict_restrict
      measurableSet_Iic,inter_comm,Ioi_inter_Iic]
    exact integrableOn_const measure_Ioc_lt_top.ne
  rw [posReal,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,setIntegral_const,
    Real.volume_real_Ioc,sub_zero,smul_eq_mul]

theorem layer_row (x : ℝ → ℝ) (c t : ℝ) :
    (∫ y, layer x c (t,y) ∂posReal) = G (t-c)*x t := by
  rw [layer_eq,(stub _ _).2,max_eq_left (G_nn _)]

theorem layer_ig (hx : Nice x) (c : ℝ) :
    Integrable (layer x c) (μ.prod posReal) := by
  have hm : Measurable (layer x c) := Measurable.ite
    (measurableSet_le measurable_snd (G_meas.comp (measurable_fst.sub measurable_const)))
    (hx.meas.comp measurable_fst) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with t
    rw [layer_eq];exact (stub _ _).1
  have hi := (mult_ig (G_intR unit c) hx).abs
  apply hi.congr
  filter_upwards with t
  rw [abs_mul,abs_of_nonneg (G_nn _),←layer_row (fun u => |x u|)]
  apply integral_congr_ae
  filter_upwards with y
  unfold layer;split <;> simp

theorem G_ge_iff (hy : 0 < y) (c t : ℝ) :
    y ≤ G (t-c) ↔ t ∈ Ioc c (c+y^(-4:ℝ)) := by
  rcases lt_or_ge c t with ht|ht
  · have hp := Real.rpow_pos_of_pos hy (-4:ℝ)
    have hu := Real.rpow_le_rpow_iff_of_neg hp (sub_pos.mpr ht) (by norm_num : (-1/4:ℝ)<0)
    rw [←Real.rpow_mul hy.le,show (-4:ℝ)*(-1/4) = 1 by norm_num,Real.rpow_one] at hu
    rw [G,posPow_of_nonneg _ (sub_nonneg.mpr ht.le),hu,mem_Ioc]
    exact ⟨fun h => ⟨ht,by linarith⟩,fun h => by linarith [h.2]⟩
  rw [G_zero (sub_nonpos.mpr ht)]
  exact iff_of_false hy.not_ge (fun h => ht.not_gt h.1)

theorem Nice.ii (hx : Nice x) (a b : ℝ) : IntervalIntegrable x volume a b := by
  rw [intervalIntegrable_iff]
  obtain ⟨C,h⟩ := hx
  exact (integrableOn_const (C:=C) measure_Ioc_lt_top.ne).mono' h.meas.aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (h.bound _))

theorem Nice.stock_delta (hx : Nice x) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioc a b, x t) = stock x b - stock x a := by
  rw [←intervalIntegral.integral_of_le hab,eq_sub_iff_add_eq',stock,stock]
  exact intervalIntegral.integral_add_adjacent_intervals (hx.ii _ _) (hx.ii _ _)

def edge (c y : ℝ) := min 1 (c+y^(-4:ℝ))

theorem edge_mem (hc : c ∈ Icc (0:ℝ) 1) (hy : 0 < y) :
    edge c y ∈ Icc c 1 :=
  ⟨le_min hc.2 (le_add_of_nonneg_right (Real.rpow_pos_of_pos hy _).le),min_le_left _ _⟩

theorem layer_col (hx : Nice x) (hc : c ∈ Icc (0:ℝ) 1) (hy : 0 < y) :
    (∫ t, layer x c (t,y) ∂μ) = stock x (edge c y)-stock x c := by
  have he : (fun t => layer x c (t,y)) = (Ioc c (c+y^(-4:ℝ))).indicator x := by
    ext t;simp only [indicator,layer,G_ge_iff hy];split <;> simp_all
  rw [he,μ,setIntegral_indicator measurableSet_Ioc]
  change (∫ t in Ioc 0 1 ∩ Ioc c (c+y^(-4:ℝ)), x t) = _
  rw [Ioc_inter_Ioc,max_eq_right hc.1]
  exact hx.stock_delta (edge_mem hc hy).1

theorem edge_one (hc : 0 ≤ c) (hy : 0 < y) (hu : y ≤ 1) : edge c y = 1 := by
  have hh := Real.rpow_le_rpow_of_nonpos hy hu (by norm_num : (-4:ℝ) ≤ 0)
  rw [Real.one_rpow] at hh
  exact min_eq_left (by linarith)

theorem stock_future (hx : Nice x) (hb : unit.mass x = 0) (hc : c ∈ Icc (0:ℝ) 1)
    (hm : IsMaxOn (stock x) (Icc (0:ℝ) 1) c) : future x c ≤ -stock x c := by
  have hi := layer_ig hx c
  have he : future x c = ∫ p, layer x c p ∂(μ.prod posReal) := by
    rw [integral_prod _ hi]
    simp only [layer_row];rfl
  have hs := stub (-stock x c) 1
  rw [max_eq_left zero_le_one,one_mul] at hs
  rw [he,integral_prod_symm _ hi,←hs.2]
  apply integral_mono_ae hi.integral_prod_right hs.1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0 < y at hy
  rw [layer_col hx hc hy]
  by_cases hu : y ≤ 1
  · have hf : stock x 1 = 0 := (unit.mass_eq x).symm.trans hb
    rw [indicator_of_mem (mem_Iic.mpr hu),edge_one hc.1 hy hu,hf,zero_sub]
  rw [indicator_of_notMem (mt mem_Iic.mp hu)]
  have hu' := edge_mem hc hy
  exact sub_nonpos.mpr (hm (show edge c y ∈ Icc (0:ℝ) 1 from ⟨hc.1.trans hu'.1,hu'.2⟩))

end Impact.Choice
