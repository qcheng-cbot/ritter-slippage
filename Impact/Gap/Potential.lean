import Impact.Gap.Boxes
import Impact.Gap.Inverse
/-!
Combining the graph certificate with the Abel inverse. The density split is
independent of the grid of the input signal.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def Potential {ι : Type} [Fintype ι] (p f g : ℝ → ℝ) (σ : ℝ) (a : ι → ℝ → ℝ) (H : ι → ℝ) :=
  ∀ t ∈ unit.dom, t < 1 →
    (∑ i, H i * a i t) + σ*(amp t)^2*p t^8 ≤ ((175:ℝ)/4)*f t*q p t + ((105:ℝ)/4)*g t*leftP p t

theorem flip_int {g : ℝ → ℝ} (h : IntegrableOn (flip g) unit.dom) :
    IntegrableOn g unit.dom := by
  have he := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h).comp_sub_left 1
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
  simpa [flip] using he.symm

def potential (p x f g : ℝ → ℝ) (t : ℝ) := ((175:ℝ)/4)*(f t*mL p x t) + ((105:ℝ)/4)*(g t*mR p x t)
def signalPower (Y : ℝ → ℝ) (t : ℝ) := (amp t)^2*moment (Y t)

@[fun_prop] theorem signalPower_cont {Y : ℝ → ℝ} (hy : Continuous Y) : Continuous (signalPower Y) :=
  (amp_cont.pow 2).mul (moment_cont.comp hy)

variable {ι : Type} [Fintype ι] {p Y x f g : ℝ → ℝ}
    {a : ι → ℝ → ℝ} {H T : ι → ℝ} {C : ι → ι → ℝ} {k σ : ℝ}

theorem Signal.potential (s : Signal p Y x) (hf : IntegrableOn f unit.dom)
    (hg : IntegrableOn g unit.dom)
    (ha' : Split p a) (hp : Potential p f g σ a H) :
    (∑ i, H i * V (a i) x) + σ*unit.mass (signalPower Y) ≤
      ((175:ℝ)/4)*prodI f (mL p x) + ((105:ℝ)/4)*prodI g (mR p x) := by
  have ha := Strict.mul_on unit hf (mL_cont s.cp s.cx)
  have hb := Strict.mul_on unit hg (mR_cont s.cp s.cx)
  have hc := unit.intg (signalPower_cont s.cy)
  have he : ((175:ℝ)/4)*prodI f (mL p x) + ((105:ℝ)/4)*prodI g (mR p x) =
      unit.mass (Gap.potential p x f g) := by
    unfold prodI Cell.mass Gap.potential
    rw [← integral_const_mul,← integral_const_mul]
    exact (integral_add (ha.const_mul _) (hb.const_mul _)).symm
  let b := fun (i : ι) (t : ℝ) => H i*(a i t*(w x t)^2)
  have hig (i : ι) : IntegrableOn (b i) unit.dom :=
    (Strict.mul_on unit (ha'.ig i) ((w_cont s.cx).pow 2)).const_mul _
  have h0 : IntegrableOn (fun t => ∑ i, b i t) unit.dom := integrable_finset_sum _ fun i _ => hig i
  have h1 : (∑ i, H i * V (a i) x) = unit.mass (fun t => ∑ i, b i t) := by
    unfold Cell.mass
    rw [integral_finset_sum _ (fun i _ => hig i)]
    simp only [V,Cell.mass,b,integral_const_mul]
  rw [he,h1,←Cell.mass_mul]
  refine le_trans (le_of_eq (integral_add h0 (hc.const_mul σ)).symm) ?_
  apply integral_mono_ae (h0.add (hc.const_mul _)) ((ha.const_mul ((175:ℝ)/4)).add (hb.const_mul ((105:ℝ)/4)))
  filter_upwards [ae_restrict_mem unit.meas,ae_restrict_of_ae (ae_ne 1)] with t ht ht1
  have hh := mul_le_mul_of_nonneg_right (hp t ht (lt_of_le_of_ne ht.2 ht1)) (sq_nonneg (w x t))
  dsimp only [Pi.add_apply,signalPower,Gap.potential,mL,mR,b]
  rw [s.moment_eq _ (unit.sub ht)]
  simp only [←mul_assoc _ _ (w x t ^ 2),←Finset.sum_mul]
  linarith only [hh]

structure Certificate (σ : ℝ) (ι : Type) [Fintype ι] where
  a : ι → ℝ → ℝ
  p : ℝ → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  H : ι → ℝ
  T : ι → ℝ
  C : ι → ι → ℝ
  k : ℝ
  positive : ∀ t ∈ unit.closed, 0 < p t
  cp : Continuous p
  left : Weak (leftP p) f
  right : Weak (flip (q p)) (flip g)
  split : Split p a
  point : Potential p f g σ a H
  edges : Edge p a C
  graph : Graph (fun i => R (a i)) H T C k

theorem Certificate.estimate (h : Certificate σ ι) {Z : ℝ → ℝ} (hy : Weak Y Z)
    (he : prodI ell (cent Y) = 0) :
    σ * unit.mass (signalPower Y) ≤ 70 * prodI Z (cent Y) := by
  obtain ⟨x,s⟩ := signal h.cp h.positive hy.cf he
  have ha := s.potential h.left.ig (flip_int h.right.ig) h.split h.point
  have hb := s.charges h.split h.edges hy h.left h.right
  have hc := s.graph h.split h.graph
  linarith only [ha,hb,hc]

theorem Certificate.centered (h : Certificate σ ι) {κ : Type} [Fintype κ] (r : Grid κ) (z : κ → ℝ) :
    ∃ b : ℝ, σ * unit.mass (signalPower (fun t => response r z t + b)) ≤
      70 * prodI (source r z) (cent (fun t => response r z t + b)) := by
  have hi := inverse r z
  obtain ⟨b,hb⟩ := center hi.cf
  have ht : Weak (fun t => response r z t + b) (fun t => source r z t + b*ell t) := by
    simpa only [mul_one] using hi.add (weak_one.scale b)
  have hh := h.estimate ht hb
  rw [prodI_add hi.ig (ell_int.const_mul b) (cent_cont ht.cf),prodI_scale,hb,mul_zero,add_zero] at hh
  exact ⟨b,hh⟩

end Impact.Gap
