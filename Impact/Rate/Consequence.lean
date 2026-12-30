import Impact.Rate.Alphabet
/-! Monotonicity, the one-block endpoint and unequal positive fees. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax
open FiniteRate

variable {P : Class} {M N : ℕ} {v : ℝ → ℝ} {s η σ k : ℝ}

theorem more (hv : Bins.Blocks v M) (h : M ≤ N) : Bins.Blocks v N := by
  obtain ⟨S,b,hS,hm,hs⟩ := hv
  refine ⟨S,fun t => (b t).castLE h,hS,fun t ht u hu htu => hm ht hu htu,?_⟩
  exact fun _ ht _ hu he => hs _ ht _ hu (Fin.ext (congrArg (@Fin.val N) he))

theorem monotone (h : Range P) : Monotone (fee P) := by
  intro M N hmn
  exact fee_le ⟨h.nn N,fun _ hv hB => (h.at_fee N).2 _ hv (more hB hmn)⟩

theorem one (h : Range P) : fee P 1 = 0 := by
  refine (fee_le ⟨le_rfl,fun v hv hB => ?_⟩).antisymm (h.nn _)
  obtain ⟨S,b,hS,_,hs⟩ := hB
  rw [zero_mul,add_zero,←triangle_eq (h.upper v hv).1]
  apply integral_nonneg_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS,
    Measure.quasiMeasurePreserving_snd.ae hS] with p ht hu
  have hx := hs _ ht _ hu (Subsingleton.elim (b p.1) (b p.2))
  apply mul_nonneg (G_nn _)
  dsimp only
  rcases mul_nonneg_iff.mp hx with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [root_pos h2];exact mul_nonneg h1 (Real.sqrt_nonneg _)
  rw [root_neg h2]
  exact mul_nonneg_of_nonpos_of_nonpos h1 (neg_nonpos.mpr (Real.sqrt_nonneg _))

def charged (P : Class) (M : ℕ) (η σ : ℝ) :=
  ∀ v, P v → Bins.Blocks v M → 0 ≤ triangle v+η*Ritter.A v+σ*Ritter.B v

theorem split_fee (hs : 0 ≤ s) : charged P M s s ↔ allowed P M s := by
  refine ⟨fun h => ⟨hs,fun v hv hb => ?_⟩,fun h v hv hb => ?_⟩
  · linarith only [h _ hv hb]
  linarith only [h.2 _ hv hb]

theorem factor_change {Q : Class} (hk : 0 < k) (h : charged P M η σ)
    (hh : ∀ v, Q v → P (Ritter.dilate k v)) : charged Q M (k*η) (σ/k) := by
  intro v hv hb
  have hu := h _ (hh v hv) (blocks_scaled hb k)
  rw [Ritter.triangle_mul hk.le,Ritter.A_mul,Ritter.B_mul] at hu
  apply nonneg_of_mul_nonneg_right _ (pow_pos hk 3)
  convert hu using 1
  field_simp

theorem finite_mul (hv : trips v) (k : ℝ) : trips (Ritter.dilate k v) :=
  ⟨hv.1.const_mul _,by unfold Ritter.dilate;rw [intervalIntegral.integral_const_mul,hv.2,mul_zero]⟩

theorem fee_product (h : Range P) (M : ℕ) (hη : 0 < η) (hσ : 0 < σ) :
    charged P M η σ ↔ fee P M ^ 2 ≤ η*σ := by
  let a := Real.sqrt (η*σ)
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hη hσ)
  have he : a^2 = η*σ := Real.sq_sqrt (mul_pos hη hσ).le
  rw [←he,sq_le_sq₀ (h.nn M) ha.le]
  constructor
  · intro hc
    have h1 := factor_change (Q:=Round) (div_pos ha hη) hc (fun v hv =>
      h.lower _ ⟨continuous_const.mul hv.1,by
        unfold Ritter.dilate;rw [Cell.mass_mul,hv.2,mul_zero]⟩)
    rw [div_mul_cancel₀ _ hη.ne',show σ/(a/η)=a by field_simp;linarith only [he]] at h1
    have hr : Range Round := ⟨fun _ => id,fun v hv => h.upper _ (h.lower v hv)⟩
    rw [h.same,←hr.same]
    exact fee_le ((split_fee ha.le).mp h1)
  intro hh
  have ha' := extend_all h ((h.safe M a).mpr hh)
  have he' := factor_change (Q:=P) (div_pos hη ha) ((split_fee ha.le).mpr ha')
    (fun v hv => finite_mul (h.upper v hv) _)
  rw [div_mul_cancel₀ _ ha.ne',show a/(η/a)=σ by field_simp;linarith only [he]] at he'
  exact he'

end Impact.Rate

