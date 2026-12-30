import Impact.Gap.Hats
/-! Enclosing the mass of a linear hat by two exact, rounded moments. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

variable {l r e : ℕ} {v : Z}

theorem two_moments (h : l < r) (hr : r ≤ T) :
    let c : Cell := ⟨time l,time r,time_lt h⟩
    c.dom ⊆ unit.dom ∧
    c.mass (rho profile.p) = (dm cap l r).val / denom ∧
    c.mass (fun t => t*rho profile.p t) = (dm mom l r).val / denom := by
  let c : Cell := ⟨time l,time r,time_lt h⟩
  have hc : c.dom ⊆ unit.dom :=
    fun _ ht => ⟨(time_nn l).trans_lt ht.1,le_trans ht.2 (time_max hr)⟩
  refine ⟨hc,?_,?_⟩
  · have he := exact_mass.mass c l r hc rfl rfl
    rw [←sub_div,sub_eq_add_neg] at he
    simpa only [dm,Z.plus_val,Z.neg_val] using he
  · have he := exact_first.mass c l r hc rfl rfl
    rw [←sub_div,sub_eq_add_neg] at he
    change c.mass _ = _
    refine Eq.trans ?_ (by simpa only [dm,Z.plus_val,Z.neg_val] using he :
      c.mass (fun t => ell t*(t*q profile.p t)) = (dm mom l r).val / denom)
    exact c.mass_congr fun t _ => by unfold rho q; ring

theorem scaled_width (h : l ≤ r) : (S:ℝ)*(time r-time l) = (↑(r^4-l^4):ℝ) := by
  rw [mul_sub,time_scaled,time_scaled,Nat.cast_sub (Nat.pow_le_pow_left h 4)]

theorem arm_rise (h : l < r) (hr : r ≤ T) :
    unit.mass (rising (time l) (time r)) =
      (upperArm l r).val / ((denom:ℝ) * ↑(r^4-l^4)) := by
  let c : Cell := ⟨time l,time r,time_lt h⟩
  obtain ⟨hc,ha,hb⟩ := two_moments h hr
  have hh := (rho_int profile.cp).mono_set hc
  have he : IntegrableOn (fun t => t*rho profile.p t) c.dom := by
    simp_rw [mul_comm _ (rho _ _)]
    exact Strict.mul_on c hh continuous_id
  have h0 : unit.mass (rising (time l) (time r)) =
      c.mass (fun t => (t*rho profile.p t - time l*rho profile.p t)/(time r-time l)) := by
    unfold Cell.mass rising
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (show Ioc (time l) (time r) ⊆ unit.dom from hc)]
    exact c.mass_congr fun t _ => by ring
  rw [h0]
  unfold Cell.mass
  rw [integral_div,integral_sub he (hh.const_mul _),integral_const_mul]
  change (c.mass (fun t => t*rho profile.p t) - time l*c.mass (rho profile.p)) / _ = _
  change c.mass (rho profile.p) = _ at ha
  change c.mass (fun t => t*rho profile.p t) = _ at hb
  rw [ha,hb,upperArm,Z.plus_val,Z.neg_val,Z.scale_val,Z.scale_val,←time_scaled,←scaled_width h.le]
  have h1 := den_pos
  have h2 := Spos
  have h3 := sub_pos.mpr (time_lt h)
  field_simp; ring

theorem arm_fall (h : l < r) (hr : r ≤ T) :
    unit.mass (falling (time l) (time r)) =
      (lowerArm l r).val / ((denom:ℝ) * ↑(r^4-l^4)) := by
  let c : Cell := ⟨time l,time r,time_lt h⟩
  obtain ⟨hc,ha,hb⟩ := two_moments h hr
  have hh := (rho_int profile.cp).mono_set hc
  have he : IntegrableOn (fun t => t*rho profile.p t) c.dom := by
    simp_rw [mul_comm _ (rho _ _)]
    exact Strict.mul_on c hh continuous_id
  have h0 : unit.mass (falling (time l) (time r)) =
      c.mass (fun t => (time r*rho profile.p t - t*rho profile.p t)/(time r-time l)) := by
    unfold Cell.mass falling
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (show Ioc (time l) (time r) ⊆ unit.dom from hc)]
    exact c.mass_congr fun t _ => by ring
  rw [h0]
  unfold Cell.mass
  rw [integral_div,integral_sub (hh.const_mul _) he,integral_const_mul]
  change (time r*c.mass (rho profile.p) - c.mass (fun t => t*rho profile.p t)) / _ = _
  change c.mass (rho profile.p) = _ at ha
  change c.mass (fun t => t*rho profile.p t) = _ at hb
  rw [ha,hb,lowerArm,Z.plus_val,Z.neg_val,Z.scale_val,Z.scale_val,←time_scaled,←scaled_width h.le]
  have h1 := den_pos
  have h2 := Spos
  have h3 := sub_pos.mpr (time_lt h)
  field_simp; ring

theorem weigh_sound {z : ℝ} (hl : l ≤ r) (h : weigh l r e v = true)
    (he : l = r → z = 0) (ht : l < r → z = v.val / ((denom:ℝ) * ↑(r^4-l^4))) :
    (e:ℝ)/scaleR ≤ z ∧ z ≤ ((e:ℝ)+1)/scaleR := by
  have hr := scaleR_pos
  rcases hl.eq_or_lt with h0|h0
  · simp only [weigh,if_pos h0,beq_iff_eq] at h
    rw [he h0,h]
    simp only [Nat.cast_zero,zero_div,zero_add,le_refl,true_and]
    positivity
  rw [ht h0]
  simp only [weigh,if_neg h0.ne,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : 0 < (↑(r^4-l^4):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h0 (by decide : 4 ≠ 0))
  have hd := den_pos
  have h1 : (e:ℝ)*(denom * (↑(r^4-l^4):ℝ)) + scaleR*(v.b:ℝ) ≤ scaleR*(v.a:ℝ) := by exact_mod_cast h.1
  have h2 : scaleR*(v.a:ℝ) ≤ ((e:ℝ)+1)*(denom * (↑(r^4-l^4):ℝ)) + scaleR*(v.b:ℝ) := by exact_mod_cast h.2
  unfold Z.val
  constructor <;> field_simp <;> linarith only [h1,h2]

theorem Run.mass {L : List Node} (h : Run L) (i : Fin L.length) :
    let u := L.get i
    (u.m:ℝ)/scaleR ≤ R (density u) ∧ R (density u) ≤ ((u.m:ℝ)+2)/scaleR := by
  have hb := h.bounds i
  have hc := h.cons i
  simp only [consistent,Bool.and_eq_true] at hc
  let u := L.get i
  have h1 := weigh_sound (z:=unit.mass (rising u.left u.tick)) hb.lo hc.2.1.2
    (by intro e; change u.l = u.z at e; simp only [rising,Node.left,Node.tick,e,Ioc_self,indicator_empty,Cell.mass];simp)
    (fun hl => arm_rise hl (hb.hi.trans hb.top))
  have h2 := weigh_sound (z:=unit.mass (falling u.tick u.right)) hb.hi hc.2.2
    (by intro e; change u.z = u.r at e; simp only [falling,Node.tick,Node.right,e,Ioc_self,indicator_empty,Cell.mass];simp)
    (fun hl => arm_fall hl hb.top)
  have he : R (density u) = unit.mass (rising u.left u.tick) + unit.mass (falling u.tick u.right) :=
    integral_add (ig_rising _ _) (ig_falling _ _)
  change (u.m:ℝ)/scaleR ≤ R (density u) ∧ R (density u) ≤ ((u.m:ℝ)+2)/scaleR
  rw [he,Node.m,Nat.cast_add]
  constructor
  · rw [add_div]; exact add_le_add h1.1 h2.1
  · refine (add_le_add h1.2 h2.2).trans_eq ?_
    rw [←add_div];dsimp [u];ring

end Panels
end Impact.Gap
