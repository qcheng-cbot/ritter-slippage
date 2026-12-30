import Impact.Rate.Slide
/-! The energy of a translated difference is a second difference in the kernel. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def quad (K f : ℝ → ℝ) (p : ℝ × ℝ) := K (p.1-p.2) * (f p.1*f p.2)
def side (f g : ℝ → ℝ) (p : ℝ × ℝ) := both p * (f p.1*g p.2)

variable {f g w : ℝ → ℝ} {h a b : ℝ}

theorem quad_gap (f : ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) :
    quad (gapK h) f p = 2*twist f f 0 p - twist f f h p - twist f f (-h) p := by
  simp only [quad,gapK,twist,sl,add_zero,←sub_eq_add_neg,sub_mul,mul_assoc]

theorem gap_ig (hf : Nice f) (h : ℝ) : Integrable (quad (gapK h) f) pairs := by
  simp only [funext (quad_gap f h)]
  exact (((twist_ig hf hf 0).const_mul 2).sub (twist_ig hf hf h)).sub (twist_ig hf hf (-h))

theorem zero_shift (f : ℝ → ℝ) : shift f 0 = f := by ext; simp [shift]

theorem energy_shift (hf : Held f) (hd : Held (diff f h)) :
    Moving.energy (diff f h) = ∫ p, quad (gapK h) f p ∂pairs := by
  have hs := held_shift hf hd
  have h1 := slide hf hf hs hs
  have h2 := slide hf hf (held_zero hf) hs
  have h3 := slide hf hf hs (held_zero hf)
  have h4 := slide hf hf (held_zero hf) (held_zero hf)
  simp only [zero_shift,sub_self,sub_zero,zero_sub] at h1 h2 h3 h4
  have he (p : ℝ × ℝ) : both p*(diff f h p.1*diff f h p.2) =
      (side (shift f h) (shift f h) p - side f (shift f h) p)
      - (side (shift f h) f p - side f f p) := by
    unfold side shift diff
    ring
  have hl : Integrable (fun p => side (shift f h) (shift f h) p - side f (shift f h) p) pairs :=
    (ig_pair hs.nice hs.nice).sub (ig_pair hf.nice hs.nice)
  have hr : Integrable (fun p => side (shift f h) f p - side f f p) pairs :=
    (ig_pair hs.nice hf.nice).sub (ig_pair hf.nice hf.nice)
  have ht : Integrable (fun p => 2*twist f f 0 p - twist f f h p) pairs :=
    ((twist_ig hf.nice hf.nice _).const_mul 2).sub (twist_ig hf.nice hf.nice h)
  simp only [Moving.energy,he,quad_gap]
  rw [integral_sub hl hr,integral_sub ht (twist_ig hf.nice hf.nice _),
    integral_sub ((twist_ig hf.nice hf.nice _).const_mul 2) (twist_ig hf.nice hf.nice _),
    integral_const_mul]
  simp only [side]
  rw [integral_sub (ig_pair hs.nice hs.nice) (ig_pair hf.nice hs.nice),
    integral_sub (ig_pair hs.nice hf.nice) (ig_pair hf.nice hf.nice),h1,h2,h3,h4]
  ring

end Impact.Rate

