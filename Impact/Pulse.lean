import Impact.Mixture
/-!
A continuous time-sharing profile. Both signs use the very same shape.
Zero durations are allowed. All moments carry a common shape factor.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


def cap (r t : ℝ) := max 0 (min 1 (min (t/r) ((1-t)/r)))
def shape (k : ℕ) (r : ℝ) := unit.mass fun t => cap r t ^ k

@[fun_prop] theorem cap_cont (r : ℝ) : Continuous (cap r) := by unfold cap; fun_prop

theorem cap_nn (r t : ℝ) : 0 ≤ cap r t := le_max_left _ _
theorem cap_le (r t : ℝ) : cap r t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem shape_nn (k : ℕ) (r : ℝ) : 0 ≤ shape k r :=
  unit.mass_nn fun t _ => pow_nonneg (cap_nn r t) _

theorem shape_le (k : ℕ) (r : ℝ) : shape k r ≤ 1 := by
  have he := unit.mass_mono ((cap_cont r).pow k) (g:=fun _ => 1) continuous_const
    (fun t _ => pow_le_one₀ (cap_nn r t) (cap_le r t))
  rwa [unit.mass_const,unit_len,mul_one] at he

theorem cap_zero {r t : ℝ} (hr : 0 < r) (ht : t ≤ 0 ∨ 1 ≤ t) : cap r t = 0 := by
  apply max_eq_left
  apply le_trans (min_le_right _ _)
  rcases ht with ht|ht
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg ht hr.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hr.le)

theorem cap_one {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioc r (1-r)) : cap r t = 1 := by
  have h : 1 ≤ min (t/r) ((1-t)/r) :=
    le_min ((one_le_div hr).2 ht.1.le) ((one_le_div hr).2 (by linarith [ht.2]))
  rw [cap,min_eq_left h,max_eq_right zero_le_one]

theorem shape_lower (k : ℕ) {r : ℝ} (hr : 0 < r) : 1-2*r ≤ shape k r := by
  have hsub : Ioc r (1-r) ⊆ unit.dom := Ioc_subset_Ioc hr.le (sub_le_self _ hr.le)
  have hm := setIntegral_mono_set (s:= Ioc r (1-r)) (unit.intg ((cap_cont r).pow k))
    (Filter.Eventually.of_forall (fun t => pow_nonneg (cap_nn r t) k))
    (Filter.Eventually.of_forall hsub)
  have hc : EqOn (fun t => cap r t ^ k) (fun _ => 1) (Ioc r (1-r)) := by
    exact fun _ ht => by simp only [cap_one hr ht,one_pow]
  rw [setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, Real.volume_real_Ioc,
    smul_eq_mul,mul_one] at hm
  exact (show 1-2*r ≤ max (1-r-r) 0 by linarith [le_max_left (1-r-r) (0:ℝ)]).trans hm

def pulse (r a : ℝ) (c : Cell) (w : Side) (t : ℝ) :=
  w.z * cap r ((t-a)/(c.len * w.d))

@[fun_prop] theorem pulse_cont (r a : ℝ) (c : Cell) (w : Side) : Continuous (pulse r a c w) := by
  unfold pulse
  fun_prop

theorem pulse_nn (r a : ℝ) (c : Cell) (w : Side) (t : ℝ) :
    0 ≤ pulse r a c w t := mul_nonneg w.zn (cap_nn _ _)

theorem pulse_zero {r a : ℝ} {c : Cell} {w : Side} {t : ℝ} (hr : 0 < r)
    (ht : t ∉ Ioc a (a+c.len*w.d)) : pulse r a c w t = 0 := by
  unfold pulse
  rw [cap_zero hr, mul_zero]
  have hd := mul_nonneg c.pos.le w.dn
  rcases hd.eq_or_lt with he|he
  · rw [← he, div_zero]
    exact Or.inl le_rfl
  by_cases h : t ≤ a
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd)
  · have h' : ¬t ≤ a+c.len*w.d := fun h' => ht ⟨lt_of_not_ge h,h'⟩
    exact Or.inr ((one_le_div he).2 (by linarith))

theorem pulse_moment {r : ℝ} (hr : 0 < r) (c : Cell) (w : Side) (a : ℝ)
    (ha : c.a ≤ a) (hb : a + c.len*w.d ≤ c.b) (k : ℕ) (hk : k ≠ 0) :
    c.mass (fun t => pulse r a c w t ^ k) = c.len * (w.d * w.z ^ k) * shape k r := by
  let D := c.len * w.d
  have hn : 0 ≤ D := mul_nonneg c.pos.le w.dn
  have hs : Ioc a (a+D) ⊆ c.dom := Ioc_subset_Ioc ha hb
  let f := fun t => pulse r a c w t ^ k
  have h0 : ∀ t ∉ Ioc a (a+D), f t = 0 := fun t ht => by
    unfold f
    rw [pulse_zero hr ht,zero_pow hk]
  have he : c.mass f = ∫ t in a..(a+D), f t := by
    rw [Cell.mass,intervalIntegral.integral_of_le (le_add_of_nonneg_right hn),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => h0 t (mt (@hs t) ht)),
      setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  change c.mass f = _
  rw [he, ← mul_assoc, show c.len * w.d = D from rfl]
  rcases hn.eq_or_lt with hd|hd
  · rw [← hd,add_zero,intervalIntegral.integral_same,zero_mul,zero_mul]
  simp only [f,pulse, mul_pow,show c.len * w.d = D from rfl]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => cap r (x/D) ^ k) a,
    intervalIntegral.integral_comp_div (fun x => cap r x ^ k) hd.ne', sub_self,
    add_sub_cancel_left, zero_div,div_self hd.ne',smul_eq_mul, shape,unit.mass_eq]
  change w.z ^ k * (D * ∫ x in (0:ℝ)..1, cap r x ^ k) =
    D * w.z ^ k * ∫ x in (0:ℝ)..1, cap r x ^ k
  ring

end Impact
