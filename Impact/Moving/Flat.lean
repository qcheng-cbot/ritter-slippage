import Impact.Moving.Improve
/-! Superlinear decay of the local L¹ translation norm forces a binary
function to have one value almost everywhere on a neighborhood. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax


variable {b : ℝ → ℝ} {c r h d A R x y : ℝ}

theorem avg_delta (hb : Integrable b) (hh : 0 < h) (x y : ℝ) :
    (middle b h y - middle b h x)*h =
      ∫ t in x-h/2..y-h/2, diff b h t := by
  have aux (u v : ℝ) : (box b h v - box b h u) = ∫ t in u..v, diff b h t := by
    have eq (s) : box b h s = ∫ t in s..s+h, b t :=
      (intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le)).symm
    simp only [diff,eq]
    rw [intervalIntegral.integral_sub (hb.comp_add_right h).intervalIntegrable hb.intervalIntegrable,
      intervalIntegral.integral_comp_add_right]
    have he (a u v : ℝ) : (∫ t in a..u, b t) + ∫ t in u..v, b t = ∫ t in a..v, b t :=
      intervalIntegral.integral_add_adjacent_intervals hb.intervalIntegrable hb.intervalIntegrable
    linarith only [he u v (v+h),he u (u+h) (v+h)]
  rw [middle,middle,avg,avg,←sub_div,div_mul_cancel₀ _ hh.ne',aux]

theorem Flag.avg_pair (hb : Flag b) (hc : win c r ⊆ unit.dom)
    (hx : x ∈ win c (r/2)) (hy : y ∈ win c (r/2)) (hxy : x ≤ y)
    (hh : 0 < h) (h1 : h ≤ r/2) :
    |middle b h y - middle b h x| * h ≤ count b c r h := by
  let I := Ioc (x-h/2) (y-h/2)
  have hi : I ⊆ win c r :=
    fun _ ht => ⟨by linarith [hx.1,ht.1],by linarith [hy.2,ht.2]⟩
  have he : (∫ t in I, |diff b h t|) = ∫ t in I, changes b c r h t :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht => (indicator_of_mem (hi ht) (fun x => |diff b h x|)).symm)
  rw [←abs_of_pos hh,←abs_mul,abs_of_pos hh,avg_delta hb.ig hh,
    intervalIntegral.integral_of_le (sub_le_sub_right hxy _)]
  apply abs_integral_le_integral_abs.trans
  rw [he]
  exact setIntegral_mono_set (hb.cost c r h).ig (Eventually.of_forall (changes_nn _ _ _ _))
    (Eventually.of_forall fun _ ht => hc (hi ht))

theorem Flag.constant (hb : Flag b) (hc : win c r ⊆ unit.dom)
    (hd : 0 < d) (hs : ∀ h : ℝ, 0 < h → h ≤ d → count b c r h ≤ A*h^(5/4:ℝ))
    (hx : x ∈ win c (r/2)) (hy : y ∈ win c (r/2)) (hxy : x ≤ y)
    (px : Tendsto (fun u => middle b u x) (𝓝[>] 0) (𝓝 (b x)))
    (py : Tendsto (fun u => middle b u y) (𝓝[>] 0) (𝓝 (b y))) : b y = b x := by
  have hr : 0 < r/2 := by linarith [hx.1,hx.2]
  have hu : Tendsto (fun h : ℝ => A * h^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hv := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).tendsto 0)
    simpa [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using hv.const_mul A
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_tendsto_of_tendsto (py.sub px).abs hu
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds hd).filter_mono nhdsWithin_le_nhds,
    (eventually_le_nhds hr).filter_mono nhdsWithin_le_nhds] with h hh h1 h2
  change 0 < h at hh
  have he := (hb.avg_pair hc hx hy hxy hh h2).trans (hs h hh h1)
  rw [show (5/4:ℝ) = 1/4+1 by norm_num,Real.rpow_add hh,Real.rpow_one,←mul_assoc] at he
  exact le_of_mul_le_mul_right he hh

theorem win_point {P : ℝ → Prop} (hp : ∀ᵐ t : ℝ, P t) (c : ℝ) (hr : 0 < r) :
    ∃ t ∈ win c r, P t := by
  by_contra! hn
  exact (isOpen_Ioo.measure_pos volume (show (win c r).Nonempty from
    ⟨c,by rw [win_iff,sub_self,abs_zero];assumption⟩)).ne'
      (measure_mono_null (show win c r ⊆ {t | ¬P t} from fun t ht => hn t ht) (ae_iff.mp hp))

theorem Flag.flat (hb : Flag b) (hR : 0 < R) (hc : win c R ⊆ unit.dom)
    (hT : Tests b c R) :
    ∃ r a : ℝ, 0 < r ∧ r ≤ R ∧ (a = 0 ∨ a = 1) ∧
      ∀ᵐ t : ℝ, t ∈ win c r → b t = a := by
  obtain ⟨r,d,A,hr,h1,hd,_,hs⟩ := hb.high hR hc hT
  obtain ⟨x,hx,px⟩ := win_point (points hb.ig) c (half_pos hr)
  refine ⟨r/2,b x,half_pos hr,by linarith,hb.bit _,?_⟩
  filter_upwards [points hb.ig] with y py
  intro hy
  rcases le_total x y with h|h
  · exact hb.constant ((win_mono h1).trans hc) hd hs hx hy h px py
  · exact (hb.constant ((win_mono h1).trans hc) hd hs hy hx h py px).symm

end Impact.Moving
