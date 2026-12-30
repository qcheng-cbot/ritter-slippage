import Impact.Gap.Trial
/-!
Panel endpoints are fourth powers of rational numbers. Consequently
their weighted masses have a common, explicitly calculable denominator.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

def time (l : ℕ) := ((l:ℝ)/T)^4

theorem time_scaled (l : ℕ) : (S:ℝ)*time l = ↑(l^4) := by
  have ht := Tpos
  unfold time S
  push_cast
  field_simp

theorem time_lt {l r : ℕ} (h : l < r) : time l < time r :=
  pow_lt_pow_left₀ (div_lt_div_of_pos_right (by exact_mod_cast h) Tpos)
    (by have := Tpos;positivity) (by decide)

theorem time_ends : time 0 = 0 ∧ time T = 1 := by
  simp [time,Tpos.ne']

theorem tick_moment (l k : ℕ) :
    time l ^ ((-3/4+(k:ℝ))+1) = ((l:ℝ)/T)^(4*k+1) := by
  have h0 := Tpos
  unfold time
  rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast _ (4*k+1)]
  congr 1
  push_cast
  ring

structure Totals (f : ℝ → ℝ) (v : ℕ → ℝ) : Prop where
  cont : Continuous f
  mass : ∀ (c : Cell) (l r : ℕ), c.dom ⊆ unit.dom → c.a = time l → c.b = time r →
    c.mass (fun t => ell t*f t) = v r - v l

theorem monomial_total (k : ℕ) :
    Totals (fun t => t^k) (fun u : ℕ => ((u:ℝ)/T)^(4*k+1)/((-3/4+(k:ℝ))+1)) := by
  refine ⟨by fun_prop,?_⟩
  intro c l r hc h1 h2
  have ht : c.mass (fun t => ell t * t^k) = c.mass (fun t => t^(-3/4+(k:ℝ))) := by
    apply c.mass_congr
    intro t hh
    have hw : 0 < t := (hc hh).1
    rw [Real.rpow_add hw,Real.rpow_natCast]
    rfl
  rw [ht,c.mass_eq,integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α:=ℝ) k])),
    h1,h2,tick_moment,tick_moment,sub_div]

variable {f g : ℝ → ℝ} {u v : ℕ → ℝ}

theorem Totals.replace (h : Totals f u)
    (hg : Continuous g) (he : ∀ t ∈ unit.closed, g t = f t) : Totals g u := by
  refine ⟨hg,?_⟩
  intro c l r hc h1 h2
  rw [←h.mass c l r hc h1 h2]
  apply c.mass_congr
  intro t ht
  rw [he t (unit.sub (hc ht))]

theorem Totals.add (h : Totals f u) (k : Totals g v) :
    Totals (fun t => f t + g t) (fun t => u t + v t) := by
  refine ⟨h.cont.add k.cont,?_⟩
  intro c l r hc h1 h2
  have he : c.mass (fun t => ell t*(f t+g t)) = c.mass (fun t => ell t*f t) +
      c.mass (fun t => ell t*g t) := by
    simp only [mul_add]
    exact integral_add (Strict.mul_on _ (ell_int.mono_set hc) h.cont)
      (Strict.mul_on _ (ell_int.mono_set hc) k.cont)
  rw [he,h.mass c l r hc h1 h2,k.mass c l r hc h1 h2]
  ring

theorem Totals.scale (h : Totals f u) (b : ℝ) :
    Totals (fun t => b*f t) (fun t => b*u t) := by
  refine ⟨continuous_const.mul h.cont,?_⟩
  intro c l r hc h1 h2
  simp only [mul_left_comm (ell _) b,Cell.mass_mul,h.mass c l r hc h1 h2,mul_sub]

end Panels
end Impact.Gap
