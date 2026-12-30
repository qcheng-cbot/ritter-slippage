import Impact.Relax.Field
/-! Take simultaneous weak limits of the first, second and fourth
moments on each side. Rational parameters suffice before removing null sets. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax


structure Summary (x : ℕ → ℝ → ℝ) (q p e : ℝ → ℝ) : Prop where
  first : Trace x q
  second : Trace (fun n t => (x n t)^2) p
  fourth : Trace (fun n t => (x n t)^4) e

variable {M : ℝ} {x y : ℕ → ℝ → ℝ} {q p e r b g : ℝ → ℝ}

theorem summarize (hc : ∀ n, Measurable (x n)) (hb : ∀ n t, |x n t| ≤ M) :
    ∃ q p e, Summary x q p e := by
  obtain ⟨q,hq⟩ := trace_exists hc hb
  obtain ⟨p,hp⟩ := trace_exists (fun n => (hc n).pow_const 2)
    (fun n t => (abs_pow (x n t) 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hb n t) _))
  obtain ⟨e,he⟩ := trace_exists (fun n => (hc n).pow_const 4)
    (fun n t => (abs_pow (x n t) 4).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hb n t) _))
  exact ⟨q,p,e,hq,hp,he⟩

theorem Summary.hull (h : Summary x q p e) (hn : ∀ n t, 0 ≤ x n t) (hb : ∀ n t, x n t ≤ M) :
    ∀ᵐ t ∂μ, Hull M (q t) (p t) (e t) := by
  have hq := (Trace.const 0).le h.first hn
  have hp := (Trace.const 0).le h.second (fun n t => sq_nonneg _)
  have he := (Trace.const 0).le h.fourth (fun n t => by positivity)
  have hl := h.second.le (h.first.scale M) (fun n t => by
    rw [sq];exact mul_le_mul_of_nonneg_right (hb n t) (hn n t))
  have hf (z : ℝ) : ∀ᵐ t ∂μ, quartic |z| (q t) (p t) ≤ e t :=
    ((h.second.scale (3*|z|^2)).sub (h.first.scale (2*|z|^3))).le h.fourth
      (fun n t => quartic_le (hn n t) z)
  have hu := ae_parameters (p:=fun t z => quartic |z| (q t) (p t) ≤ e t)
    (fun t => isClosed_le (by unfold quartic;fun_prop) continuous_const) hf
  filter_upwards [hq,hp,he,hl,hu] with t a c d l f
  exact ⟨a,c,d,l,f⟩

theorem Summary.budget (hx : Summary x q p e) (hy : Summary y r b g)
    (hd : ∀ n t, x n t*y n t = 0) :
    ∀ᵐ t ∂μ, ∀ a f : ℝ, spent a (q t) (p t) + spent f (r t) (b t) ≤ 1 := by
  have hh (a f : ℝ) : ∀ᵐ t ∂μ, spent a (q t) (p t) + spent f (r t) (b t) ≤ 1 := by
    apply (((hx.first.scale (2*a)).sub (hx.second.scale (a^2))).add
      ((hy.first.scale (2*f)).sub (hy.second.scale (f^2)))).le (Trace.const 1)
    intro n t
    dsimp only
    linarith only [sq_nonneg (1-a*x n t-f*y n t),congrArg (fun v => 2*a*f*v) (hd n t)]
  have hu (a : ℝ) : ∀ᵐ t ∂μ, ∀ f : ℝ, spent a (q t) (p t) + spent f (r t) (b t) ≤ 1 :=
    ae_parameters (p:=fun t f => spent a (q t) (p t) + spent f (r t) (b t) ≤ 1)
      (fun _ => isClosed_le (by unfold spent;fun_prop) continuous_const) (hh a)
  apply ae_parameters _ hu
  intro t
  have he : {a | ∀ f : ℝ, spent a (q t) (p t) + spent f (r t) (b t) ≤ 1} =
      ⋂ f : ℝ, {a | spent a (q t) (p t) + spent f (r t) (b t) ≤ 1} := by ext; simp
  rw [he]
  exact isClosed_iInter fun _ => isClosed_le (by unfold spent;fun_prop) continuous_const

def zeroMix : Mix := ⟨⟨0,0,le_rfl,le_rfl⟩,⟨0,0,le_rfl,le_rfl⟩,by norm_num⟩

theorem realize (hm : 0 ≤ M) (hx : Summary x q p e) (hy : Summary y r b g)
    (h : ∀ᵐ t ∂μ, Both M 1 (q t) (p t) (e t) (r t) (b t) (g t)) :
    ∃ m : ℝ → Mix, Lane M (fun t => (m t).buy) ∧ Lane M (fun t => (m t).sell) ∧
       (fun t => p t-b t) =ᵐ[μ] X m ∧ (fun t => q t-r t) =ᵐ[μ] Z m ∧
       (fun t => p t+b t) =ᵐ[μ] volumeRate m ∧ (square m ≤ᵐ[μ] fun t => e t+g t) ∧
       q =ᵐ[μ] (fun t => (m t).buy.q) ∧ p =ᵐ[μ] (fun t => (m t).buy.p) ∧
       r =ᵐ[μ] (fun t => (m t).sell.q) ∧ b =ᵐ[μ] (fun t => (m t).sell.p) := by
  classical
  let P := fun t => Both M 1 (q t) (p t) (e t) (r t) (b t) (g t)
  obtain ⟨s,hs,me,hn⟩ := exists_measurable_superset_of_null (show μ {t | ¬ P t} = 0 from h)
  have ok (t : ℝ) (ht : t ∉ s) : P t := by
    by_contra hh
    exact ht (hs hh)
  let m := fun t => if he : t ∈ s then zeroMix else (ok t he).mix
  have mi : ∀ᵐ t ∂μ, t ∉ s := by
    rw [ae_iff]
    simpa using hn
  have buy : Lane M (fun t => (m t).buy) := by
    constructor
    · have eq : (fun t => (m t).buy.z) = fun t => if t ∈ s then 0 else p t/q t := by
        ext t; by_cases h0 : t ∈ s <;> simp only [m,dif_pos,h0,if_true,if_false] <;> rfl
      rw [eq]
      exact Measurable.ite me measurable_const (hx.second.meas.div hx.first.meas)
    · have eq : (fun t => (m t).buy.d) = fun t => if t ∈ s then 0 else q t^2/p t/1 := by
        ext t; by_cases h0 : t ∈ s <;> simp only [m,dif_pos,h0,if_true,if_false] <;> rfl
      rw [eq]
      exact Measurable.ite me measurable_const (((hx.first.meas.pow_const 2).div hx.second.meas).div measurable_const)
    · intro t
      unfold m
      split
      · exact hm
      next ht => exact (ok t ht).buy.bounded zero_lt_one hm
    · exact fun t => (m t).buy_le
  have sell : Lane M (fun t => (m t).sell) := by
    constructor
    · have eq : (fun t => (m t).sell.z) = fun t => if t ∈ s then 0 else b t/r t := by
        ext t; by_cases h0 : t ∈ s <;> simp only [m,dif_pos,h0,if_true,if_false] <;> rfl
      rw [eq]
      exact Measurable.ite me measurable_const (hy.second.meas.div hy.first.meas)
    · have eq : (fun t => (m t).sell.d) = fun t => if t ∈ s then 0 else r t^2/b t/1 := by
        ext t; by_cases h0 : t ∈ s <;> simp only [m,dif_pos,h0,if_true,if_false] <;> rfl
      rw [eq]
      exact Measurable.ite me measurable_const (((hy.first.meas.pow_const 2).div hy.second.meas).div measurable_const)
    · intro t
      unfold m
      split
      · exact hm
      next ht => exact (ok t ht).sell.bounded zero_lt_one hm
    · exact fun t => (m t).sell_le
  refine ⟨m,buy,sell,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    filter_upwards [mi] with t ht
    have he := (ok t ht).match_all
    have ha := (ok t ht).buy.moments (ok t ht).pos (fun a =>
      by simpa [spent] using (ok t ht).space a 0)
    have hb := (ok t ht).sell.moments (ok t ht).pos (fun a =>
      by simpa [spent] using (ok t ht).space 0 a)
    simp only [one_mul] at he ha hb
    simp only [X,Z,volumeRate,square,m,dif_neg ht]
  · exact he.1.symm
  · exact he.2.1.symm
  · exact he.2.2.2.symm
  · exact he.2.2.1
  · exact ha.1.symm
  · exact ha.2.1.symm
  · exact hb.1.symm
  · exact hb.2.1.symm

end Impact.Relax
