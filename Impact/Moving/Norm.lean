import Impact.Moving.Split
/-! Elementary estimates on integral squares. No Fourier transform or
Sobolev space identification is used. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

def shift (f : ℝ → ℝ) (h : ℝ) (x : ℝ) := f (x+h)
def diff (f : ℝ → ℝ) (h : ℝ) (x : ℝ) := f (x+h) - f x
def avg (f : ℝ → ℝ) (r : ℝ) (x : ℝ) := box f r x / r

structure Small (f : ℝ → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  meas : Measurable f
  ig : Integrable (fun x => f x ^ 2)
  le : sq f ≤ a^2

variable {f g : ℝ → ℝ} {a b h r : ℝ}

theorem Small.mono (h : Small f a) (hab : a ≤ b) : Small f b :=
  ⟨h.pos.trans_le hab,h.meas,h.ig,h.le.trans (pow_le_pow_left₀ h.pos.le hab 2)⟩

theorem Small.move (h : Small f a) (d : ℝ) : Small (shift f d) a :=
  ⟨h.pos,h.meas.comp (measurable_id.add measurable_const),h.ig.comp_add_right d,(integral_add_right_eq_self (fun t => f t^2) d).trans_le h.le⟩

theorem Small.neg (h : Small f a) : Small (fun t => -f t) a := by
  refine ⟨h.pos,h.meas.neg,?_,?_⟩
  · simpa only [neg_sq] using h.ig
  · simpa only [sq,neg_sq] using h.le

theorem Small.add (hf : Small f a) (hg : Small g b) :
    Small (fun x => f x + g x) (a+b) := by
  have ha := hf.pos
  have hb := hg.pos
  have hp := mul_pos ha hb
  have he := (hf.ig.const_mul (b*(a+b))).add (hg.ig.const_mul (a*(a+b)))
  have hm : AEStronglyMeasurable (fun x => (f x + g x)^2) volume :=
    ((hf.meas.add hg.meas).pow_const 2).aestronglyMeasurable
  have hle : ∀ x, a*b*(f x + g x)^2 ≤ b*(a+b)*f x^2 + a*(a+b)*g x^2 := by
    intro x;linarith only [sq_nonneg (b*f x-a*g x)]
  have hi : Integrable (fun x => a*b*(f x+g x)^2) := by
    apply he.mono' (aestronglyMeasurable_const.mul hm)
    exact Eventually.of_forall (fun x => by
      dsimp only [Pi.mul_apply,Pi.add_apply]
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
      exact hle x)
  refine ⟨add_pos ha hb,hf.meas.add hg.meas,?_,?_⟩
  · have h0 := hi.const_mul (a*b)⁻¹
    simpa only [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul] using h0
  · have hh := integral_mono hi he hle
    simp only [Pi.add_apply] at hh
    rw [integral_const_mul,integral_add (f:=fun x => b*(a+b)*f x^2)
      (g:=fun x => a*(a+b)*g x^2) (hf.ig.const_mul _) (hg.ig.const_mul _),
      integral_const_mul,integral_const_mul] at hh
    apply le_of_mul_le_mul_left _ hp
    have h1 := mul_le_mul_of_nonneg_left hf.le (mul_pos hb (add_pos ha hb)).le
    have h2 := mul_le_mul_of_nonneg_left hg.le (mul_pos ha (add_pos ha hb)).le
    unfold sq at h1 h2
    change a*b*(∫ t, (f t+g t)^2) ≤ _
    linarith only [hh,h1,h2]

theorem Small.sub (hf : Small f a) (hg : Small g b) :
    Small (fun x => f x - g x) (a+b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Small.half (hf : Small f a) : Small (fun x => f x/2) (a/2) := by
  refine ⟨half_pos hf.pos,hf.meas.div_const _,?_,?_⟩
  · simp only [div_pow]
    exact hf.ig.div_const _
  · simp only [sq,div_pow,integral_div]
    exact div_le_div_of_nonneg_right hf.le (by norm_num)

theorem Held.avg_small (hf : Held f) (hh : 0 < h) (ha : 0 < a)
    (hc : 13*energy f ≤ h^(3/4:ℝ)*a^2) : Small (avg f h) a := by
  have hh' := hf.single hh
  have he := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hh.le (9/4))
  rw [←mul_assoc _ (h^(3/4:ℝ)),←Real.rpow_add hh] at he
  norm_num at he
  refine ⟨ha,(hf.box_cont hh.le).measurable.div_const _,?_,?_⟩
  · simp only [avg,div_pow]
    exact (hf.box_ig hh.le).div_const _
  · simp only [sq,avg,div_pow,integral_div]
    rw [div_le_iff₀ (sq_pos_of_pos hh)]
    apply le_of_mul_le_mul_left _ hh
    exact hh'.trans (by linarith only [he])

end Impact.Moving
