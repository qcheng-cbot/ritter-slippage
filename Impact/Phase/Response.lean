import Impact.Phase.Local
/-! The common bounds needed for either direction of the causal kernel.
In particular, each test is against genuine Lebesgue measurable data. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize
open Relax hiding cut reflect

structure Response (T : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  meas : ∀ {v}, Nice v → Measurable (T v)
  lin : ∀ {g v}, Nice g → Nice v → ∀ a b t : ℝ,
    T (fun u => a*g u-b*v u) t = a*T g t-b*T v t
  first : ∀ {v V t u}, Relax.Field V v → t ∈ Icc (0:ℝ) 1 → u ∈ Icc (0:ℝ) 1 →
    |T v t - T v u| ≤ 3*V*rad (u-t)
  second : ∀ {v h d C A t}, Nice v → 0 < h → h ≤ 1 → 0 < d → d ≤ t-h →
    d ≤ 1-(t+h) → 0 < C → |A| ≤ C → (∀ᵐ u : ℝ, |v u-A| ≤ C*rad (u-t)) →
    |bend (T v) h t| ≤ residueBound C d*h^(3/2:ℝ)

theorem respPast : Response past := by
  refine ⟨?_,?_,fun hv ht hu => pot' hv ht hu,
    fun hv hh h1 hd ht hu hc ha he => bend_past_bound hv hh h1 hd ht hu hc ha he⟩
  · intro v hv
    have hm : Measurable (fun p : ℝ × ℝ => G (p.1-p.2)*v p.2) :=
      (G_meas.comp (measurable_fst.sub measurable_snd)).mul (hv.meas.comp measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  intro g v hg hv a b t
  simp only [past,mul_sub,mul_left_comm (G _),Cell.mass]
  rw [integral_sub ((mult_ig (G_intL unit t) hg).const_mul a)
    ((mult_ig (G_intL unit t) hv).const_mul b),integral_const_mul,integral_const_mul]

theorem respFuture : Response future := by
  refine ⟨?_,?_,fun hv ht hu => pot hv ht hu,
    fun hv hh h1 hd ht hu hc ha he => bend_future_bound hv hh h1 hd ht hu hc ha he⟩
  · intro v hv
    have hm : Measurable (fun p : ℝ × ℝ => G (p.2-p.1)*v p.2) :=
      (G_meas.comp (measurable_snd.sub measurable_fst)).mul (hv.meas.comp measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  intro g v hg hv a b t
  simp only [future,mul_sub,mul_left_comm (G _),Cell.mass]
  rw [integral_sub ((mult_ig (G_intR unit t) hg).const_mul a)
    ((mult_ig (G_intR unit t) hv).const_mul b),integral_const_mul,integral_const_mul]

structure Slice (c r d : ℝ) : Prop where
  radius : 0 < r
  margin : 0 < d
  inside : ∀ t ∈ win c (2*r), d ≤ t ∧ d ≤ 1-t

variable {c r d h t l M K V u : ℝ} {p v a b : ℝ → ℝ} {T : (ℝ → ℝ) → ℝ → ℝ}

theorem Slice.mem (s : Slice c r d) (ht : t ∈ win c (2*r)) : t ∈ Icc (0:ℝ) 1 :=
  ⟨s.margin.le.trans (s.inside _ ht).1,by linarith only [s.margin,(s.inside _ ht).2]⟩

theorem Slice.sub (s : Slice c r d) : win c r ⊆ unit.dom := by
  intro u hu
  have hi := win_mono (show r ≤ 2*r by linarith [s.radius]) hu
  exact ⟨s.margin.trans_le (s.inside u hi).1,(s.mem hi).2⟩

theorem Slice.triple (s : Slice c r d) (ht : t ∈ win c r) (hh : 0 < h) (hu : h ≤ r/2) :
    t ∈ win c (2*r) ∧ t+h ∈ win c (2*r) ∧ t+2*h ∈ win c (2*r) :=
  ⟨win_mono (by linarith) ht,nearby s.radius le_rfl ht hh.le (by linarith),
    nearby s.radius le_rfl ht (by linarith) (by linarith)⟩

theorem Response.delta (hT : Response T) (hv : Relax.Field V v) (ht : t ∈ Icc (0:ℝ) 1) (hu : t+h ∈ Icc (0:ℝ) 1) :
    |diff (T v) h t| ≤ 3*V*rad h := by
  rw [diff,abs_sub_comm]
  simpa using hT.first hv ht hu

theorem Local.bend (hv : Local p v a b c r l M K V) (hT : Response T) (s : Slice c r d)
    (ht : t ∈ win c r) (hh : 0 < h) (hu : h ≤ r/2) (h1 : h ≤ 1) :
    |cut c r (t+h)*Phase.bend (T (localize p c r)) h (t+h) -
      coeff a b c r (t+h)*Phase.bend (T v) h (t+h)| ≤
      residueBound (lockBound r l M K V) d*h^(3/2:ℝ) := by
  obtain ⟨H,_,G⟩ := s.triple ht hh hu
  have he := hT.second (hv.nice (t+h)) hh h1 s.margin (show d ≤ t+h-h by
    rw [add_sub_cancel_right];exact (s.inside _ H).1)
    (show d ≤ 1-(t+h+h) by rw [show t+h+h=t+2*h by ring];exact (s.inside _ G).2)
    hv.pos (hv.constant _) (hv.freeze _)
  have hi : Nice (localize p c r) := ⟨_,locField hv.p1 _ _⟩
  have hj : Nice v := ⟨_,hv.val⟩
  have hk (w : ℝ) : T (lock p v a b c r (t+h)) w =
      cut c r (t+h) * T (localize p c r) w - coeff a b c r (t+h) * T v w :=
    hT.lin hi hj _ _ _
  simp only [Phase.bend,hk] at he ⊢
  ring_nf at he ⊢
  exact he

end Impact.Phase

