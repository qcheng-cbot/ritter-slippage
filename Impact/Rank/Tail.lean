import Impact.Rank.Ceiling
/-! The same two certificates control both unbounded tails. A substitution
by the fourth root transfers the middle gap to the other comparison. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap

def radRoot (m : ℝ) := m ^ (1/4:ℝ)

theorem radRoot_ok {m : ℝ} (hm : 0 ≤ m) : 0 ≤ radRoot m ∧ (radRoot m)^4=m := by
  unfold radRoot
  refine ⟨by positivity,?_⟩
  rw [←Real.rpow_mul_natCast hm]
  norm_num

theorem separate {r x : ℝ} (hr : 0 ≤ r) (ho : r ≤ 4/5 ∨ 50 ≤ r) :
    Far |r*x| ∨ Apart |x| := by
  rcases le_or_gt |x| (1/10) with hx|hx
  · exact Or.inr (.inl hx)
  rcases le_or_gt (5/8) |x| with hx'|hx'
  · exact Or.inr (.inr hx')
  rw [abs_mul,abs_of_nonneg hr]
  apply Or.inl
  rcases ho with h|h
  · exact Or.inl (by linarith only [mul_le_mul h hx'.le (abs_nonneg x) (by norm_num)])
  exact Or.inr (by linarith only [mul_le_mul h hx.le (by norm_num) hr])

variable {v w : Site} {s : Slope} {p q : Guard} {i j : Cap}
    {a b c d h W m : ℝ} {T : ℕ}

theorem tail_algebra {u x r E G B μ : ℝ} (hr : 0 ≤ r) (hx : u=r*x)
    (hc : G*u^8 ≤ E) (he : 2*h*eta x ≤ G*x^8 + μ*c*x^5 + B) :
    2*r^4*h*eta u ≤ E + μ*r^3*c*u^5 + B*(r^4)^2 := by
  subst u
  rw [eta_mul hr]
  linarith only [hc,mul_le_mul_of_nonneg_left he (show 0 ≤ r^8 by positivity)]

theorem tail_pair (hb : Bounds a b v w (blank T s.dir) W c d h 0 0)
    (hp : Guard.check T v p = true) (hq : Guard.check T w q = true)
    (hi : s.check v p i = true) (hj : s.check w q j = true)
    (hm : 0 ≤ m) (ho : m ≤ 2/5 ∨ 10000000 ≤ m) (u z : ℝ) :
    2*m*h*eta u ≤ atom T W c d u z + s.mu*(radRoot m)^3*c*u^5 + mix a b i.bill j.bill*m^2 := by
  have hc := hb.lower (Guard.small hp) (Guard.small hq) u z trivial
  obtain ⟨hr,hrm⟩ := radRoot_ok hm
  rcases hr.eq_or_lt with h0|hr'
  · rw [←h0,←hrm,←h0]
    have hn : 0 ≤ mix a b p.g q.g := by
      have ha := hb.na
      have hh := hb.nb
      unfold mix blend
      positivity
    simpa using (mul_nonneg hn (show 0 ≤ u^8 by positivity)).trans hc
  have h1 : radRoot m ≤ 4/5 ∨ 50 ≤ radRoot m := by
    rw [←hrm] at ho
    rcases ho with h|h
    · exact .inl (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) (by norm_num; linarith only [h]))
    exact .inr (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hr (by norm_num;linarith only [h]))
  let x := u/radRoot m
  have hx : u=radRoot m*x := (mul_div_cancel₀ u hr'.ne').symm
  have hh := separate (x:=x) hr h1
  rw [←hx] at hh
  nth_rw 1 3 [←hrm]
  rcases hh with hfar|hapart
  · exact tail_algebra hr hx (hb.lower (Guard.large hp) (Guard.large hq) u z hfar)
      (Slope.average hb.na hb.nb hb.along hb.lift (Slope.general hi) (Slope.general hj) x trivial)
  exact tail_algebra hr hx hc
    (Slope.average hb.na hb.nb hb.along hb.lift (Slope.partial_ok hi) (Slope.partial_ok hj) x hapart)

end Impact.Rank
