import Impact.Rate.Kernel
/-! Translation of two zero-extended inputs may be transferred to the kernel. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def sl (h : ℝ) (p : ℝ × ℝ) := evenK (p.1-p.2+h)
def twist (f g : ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) := sl h p * (f p.1*g p.2)

variable {f g w : ℝ → ℝ} {h a b : ℝ}

theorem sl_zero (p : ℝ × ℝ) : sl 0 p = both p := by
  simp [sl,evenK,both,kern]

theorem sl_row (t u h : ℝ) : sl h (t,u) = both (t+h,u) := by
  rw [sl,evenK,both,kern,kern]
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [show t-u+h=t+h-u by ring,neg_sub]

theorem sl_ig (h : ℝ) : Integrable (sl h) pairs := by
  have hm : Measurable (sl h) :=
    evenMeas.comp ((measurable_fst.sub measurable_snd).add measurable_const)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  simp only [sl_row]
  refine ⟨Eventually.of_forall fun t => both_integrable _,?_⟩
  have he (t : ℝ) : (∫ u, ‖both (t,u)‖ ∂μ) =
      F (t-unit.a)-F (t-unit.b)+(F (unit.b-t)-F (unit.a-t)) := by
    simp only [Real.norm_eq_abs,abs_of_nonneg (both_nn _)]
    simp only [μ,both,kern,Prod.snd_swap,Prod.fst_swap]
    rw [integral_add (G_intL unit t) (G_intR unit t)]
    exact congrArg₂ (·+·) (row _ _) (col _ _)
  simp only [he]
  exact unit.intg (by fun_prop)

theorem twist_ig (hf : Nice f) (hg : Nice g) (h : ℝ) : Integrable (twist f g h) pairs :=
  hf.choose_spec.ig_rect hg.choose_spec _ _ (sl_ig _)

theorem whole (hf : Held f) (hg : Held g) (h : ℝ) :
    (∫ p, twist f g h p ∂pairs) = ∫ t, ∫ u, evenK (t-u+h)*(f t*g u) := by
  rw [integral_prod _ (twist_ig hf.nice hg.nice _),μ,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      simp only [twist,hf.off t ht,zero_mul,mul_zero,integral_zero])]
  apply integral_congr_ae
  filter_upwards with t
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => by simp only [twist,hg.off u hu,mul_zero])

theorem slide (hf : Held f) (hg : Held g) (h1 : Held (shift f a)) (h2 : Held (shift g b)) :
    (∫ p, both p*(shift f a p.1*shift g b p.2) ∂pairs) =
      ∫ p, twist f g (b-a) p ∂pairs := by
  have h0 := whole h1 h2 0
  simp only [twist,sl_zero,add_zero] at h0
  rw [h0,whole hf hg,← integral_add_right_eq_self
    (fun t => ∫ u, evenK (t-u+(b-a))*(f t*g u)) a]
  apply integral_congr_ae
  filter_upwards with t
  rw [←integral_add_right_eq_self (fun u => evenK (t+a-u+(b-a))*(f (t+a)*g u)) b]
  simp only [shift,show ∀ u, t+a-(u+b)+(b-a)=t-u from fun _ => by ring]

theorem held_shift (hf : Held f) (hd : Held (diff f h)) : Held (shift f h) := by
  refine ⟨nice_shift hf.nice h,fun t ht => ?_⟩
  have he := hd.off t ht
  rw [diff,hf.off t ht,sub_zero] at he
  exact he

theorem held_zero (hf : Held f) : Held (shift f 0) := by
  rwa [show shift f 0 = f by ext t; simp [shift]]

end Impact.Rate

