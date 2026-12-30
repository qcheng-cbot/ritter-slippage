import Impact.Mesh.Boost
/-! Both endpoint cells of a shifted lattice must be shortened.
Use an oscillation estimate for potentials on arbitrary intervals. -/
noncomputable section
open Set MeasureTheory Filter
namespace Impact.Mesh
open Phase

theorem diff_cell {c : Cell} {u w : ℝ} (hu : c.a ≤ u) (h : u ≤ w) (hw : w ≤ c.b) :
    c.mass (fun t => |G (t-u) - G (t-w)|) ≤ 2*F (w-u) := by
  let f := fun t => G (t-u)
  let g := fun t => G (t-w)
  let z := (Ioc c.a w).indicator f
  have hf : IntegrableOn f c.dom := G_intR _ _
  have hg : IntegrableOn g c.dom := G_intR _ _
  have hz : IntegrableOn z c.dom := hf.indicator measurableSet_Ioc
  have hm : c.mass (fun t => |f t - g t|) = c.mass (fun t => 2*z t - (f t - g t)) := by
    apply c.mass_congr
    intro t ht
    rcases le_total t w with h'|h'
    · have he : z t = f t := indicator_of_mem (show t ∈ Ioc c.a w from ⟨ht.1,h'⟩) f
      have h0 : g t = 0 := G_zero (sub_nonpos.mpr h')
      rw [he,h0,sub_zero,abs_of_nonneg (show 0 ≤ f t from G_nn _)]
      ring
    · rcases h'.eq_or_lt with e|e
      · subst t
        have he : z w = f w := indicator_of_mem (show w ∈ Ioc c.a w from ⟨ht.1,le_rfl⟩) f
        have h0 : g w = 0 := G_zero (sub_nonpos.mpr le_rfl)
        rw [he,h0,sub_zero,abs_of_nonneg (show 0 ≤ f w from G_nn _)]
        ring
      · have he : z t = 0 := indicator_of_notMem (show t ∉ Ioc c.a w from
            fun hh => e.not_ge hh.2) f
        have hfg : f t ≤ g t := G_anti (sub_pos.mpr e) (sub_le_sub_left h _)
        rw [he,abs_of_nonpos (sub_nonpos.mpr hfg)]
        ring
  have h1 : (∫ t in c.dom, z t) = F (w-u) := by
    have hs : Ioc c.a w ⊆ c.dom := Ioc_subset_Ioc le_rfl hw
    unfold z f
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hs,
      ← intervalIntegral.integral_of_le (hu.trans h), intervalIntegral.integral_comp_sub_right,
      G_int,F_zero (sub_nonpos.mpr hu),sub_zero]
  have h2 : c.mass g ≤ c.mass f := by
    unfold f g
    rw [col,col,F_zero (sub_nonpos.mpr (show c.a ≤ w from hu.trans h)),
      F_zero (sub_nonpos.mpr (show c.a ≤ u from hu)),sub_zero,sub_zero]
    exact F_mono (sub_le_sub_left h _)
  change c.mass (fun t => |f t - g t|) ≤ _
  rw [hm,Cell.mass,integral_sub (g:=fun t => f t - g t) (hz.const_mul _) (hf.sub hg),
    integral_const_mul,integral_sub hf hg,h1]
  unfold Cell.mass at h2
  linarith only [h2]

theorem outside (c : Cell) (u v : ℝ) :
    c.mass (fun t => |G (t-u)-G (t-v)|) ≤ 3*rad (u-v) := by
  wlog hu : u ≤ v generalizing u v
  · simpa only [abs_sub_comm (G (_-v)) (G (_-u)),rad_swap v u] using this v u (le_of_not_ge hu)
  let d : Cell := ⟨min c.a u,max c.b v,
    lt_of_le_of_lt (min_le_left _ _) (c.lt.trans_le (le_max_left _ _))⟩
  have hi : c.dom ⊆ d.dom :=
    Ioc_subset_Ioc (min_le_left _ _) (le_max_left _ _)
  have he : IntegrableOn (fun t => |G (t-u)-G (t-v)|) d.dom :=
    ((G_intR _ _).sub (G_intR _ _)).abs
  have hm := setIntegral_mono_set he (Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall hi)
  apply hm.trans
  apply (diff_cell (c:=d) (min_le_right _ _) hu (le_max_right _ _)).trans
  rw [rad_swap,F,posPow_of_nonneg _ (sub_nonneg.mpr hu),←rad_eq (sub_nonneg.mpr hu)]
  linarith only [rad_nn (v-u)]

theorem outside' (c : Cell) (u v : ℝ) :
    c.mass (fun t => |G (u-t)-G (v-t)|) ≤ 3*rad (u-v) := by
  let d : Cell := ⟨-c.b,-c.a,neg_lt_neg c.lt⟩
  have hh := outside d (-u) (-v)
  rw [Cell.mass_eq,neg_sub_neg,rad_swap] at hh
  simp only [d,sub_neg_eq_add] at hh
  rw [Cell.mass_eq]
  have he := intervalIntegral.integral_comp_neg (a:=c.a) (b:=c.b)
    (fun t => |G (t+u)-G (t+v)|)
  simp only [neg_add_eq_sub] at he
  exact he.trans_le hh

end Impact.Mesh
