import Impact.Rank.Rounded
import Impact.Gap.Powers

/-! Certified local inequalities on each pricing segment. -/
noncomputable section
namespace Impact.Rank
open Gap

def Sign (i : ℤ) := i = 1 ∨ i = -1

theorem choose_sign (x : ℝ) : ∃ i : ℤ, Sign i ∧ x = i*|x| := by
  rcases le_total 0 x with h|h
  · exact ⟨1,.inl rfl,by simp [abs_of_nonneg h]⟩
  exact ⟨-1,.inr rfl,by simp [abs_of_nonpos h]⟩

def PerNode (t : Ticket) (v : Site) (p : Pay) :=
  ∀ i j, Sign i → Sign j → ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → 0 ≤ (t.build v p.cash i j).val x z

theorem Ticket.sound {t : Ticket} {v : Site} {p : Pay} (hw : t.check v p = true) :
    PerNode t v p := by
  simp only [check,Bool.and_eq_true] at hw
  rintro i j (rfl|rfl) (rfl|rfl) x z hx hz
  · exact Radial.full_ok hw.1.1.1 hx z hz
  · exact Radial.full_ok hw.1.1.2 hx z hz
  · exact Radial.full_ok hw.1.2 hx z hz
  exact Radial.full_ok hw.2 hx z hz

theorem mixed_eval (a b : ℝ) (p q : Radial) (x z : ℝ) :
    blend a b (p.val x z) (q.val x z) =
    blend a b p.d q.d*z^4 + (blend a b p.a0 q.a0 + blend a b p.a3 q.a3*x^3)*z^2 +
    (blend a b p.b0 q.b0 + blend a b p.b5 q.b5*x^5)*z +
      (blend a b p.c0 q.c0 + blend a b p.c3 q.c3*x^3 +
        blend a b p.c4 q.c4*x^4 + blend a b p.c5 q.c5*x^5 + blend a b p.c8 q.c8*x^8) := by
  unfold blend Radial.val Radial.A Radial.B Radial.C
  ring

def atom (T W c d u z : ℝ) :=
  W*(T*(z^4+z^2+u^3*(z*|z|))-crossLoss*c*u^5*z)+d*u^8

def localTerm (t : Ticket) (W c d h f g u z : ℝ) :=
  atom t.mult W c d u z + W*(t.L*(z*|z|)-f*z+g*u^3/cutInv) +
    t.mu*c*u^5-((t.l:ℝ)+t.h)*h*eta u

def comparison (t : Ticket) (W c d h f g bill : ℝ) (i j : ℤ) (x z : ℝ) :=
  priceScale*t.mult*W*z^4 + (((priceScale:ℝ)*t.mult+j*t.bias)*W +
      (i:ℝ)*j*(priceScale*t.mult:ℝ)*W*x^3)*z^2 +
    (-(j:ℝ)*priceScale*(W*f) + -(i:ℝ)*j*priceScale*crossLoss*(W*c)*x^5)*z +
      (bill + (i:ℝ)*priceScale*(W*g)/cutInv*x^3 +
        -(i:ℝ)*priceScale*(t.l+t.h:ℝ)*h*x^4 + (i:ℝ)*t.weight*c*x^5 + priceScale*d*x^8)

variable {t : Ticket} {a b W c d h f g x z : ℝ} {v w : Site} {p q : Pay} {i j : ℤ}

theorem Bounds.comparison_le (hh : Bounds a b v w t W c d h f g)
    (p q : Pay) (i j : ℤ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    blend a b ((t.build v p.cash i j).val x z) ((t.build w q.cash i j).val x z) ≤
      comparison t W c d h f g (blend a b p.cash q.cash) i j x z := by
  rw [mixed_eval]
  unfold comparison
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · exact mul_le_mul_of_nonneg_right (hh.lead _ _ _ _) (by positivity)
      exact mul_le_mul_of_nonneg_right (add_le_add (hh.a0 _ _ _ _)
        (mul_le_mul_of_nonneg_right (hh.a3 _ _ _ _) (by positivity))) (by positivity)
    exact mul_le_mul_of_nonneg_right (add_le_add (hh.b0 _ _ _ _)
      (mul_le_mul_of_nonneg_right (hh.b5 _ _ _ _) (by positivity))) hz
  apply add_le_add _ (mul_le_mul_of_nonneg_right (hh.c8 _ _ _ _) (by positivity))
  apply add_le_add _ (mul_le_mul_of_nonneg_right (hh.c5 _ _ _ _) (by positivity))
  apply add_le_add _ (mul_le_mul_of_nonneg_right (hh.c4 _ _ _ _) (by positivity))
  apply add_le_add _ (mul_le_mul_of_nonneg_right (hh.c3 _ _ _ _) (by positivity))
  simp [Ticket.build]

theorem comparison_eq (t : Ticket) (W c d h f g a b x z : ℝ) (p q : Pay)
    (hi : Sign i) (hj : Sign j) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    1/priceScale * comparison t W c d h f g (blend a b p.cash q.cash) i j x z =
    localTerm t W c d h f g (i*x) (j*z) + blend a b p.fee q.fee := by
  unfold comparison localTerm Ticket.L Ticket.mu Pay.fee blend atom
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    norm_num [priceScale,abs_of_nonneg hz,eta,abs_of_nonneg hx] <;> ring

theorem Bounds.local_ge (hh : Bounds a b v w t W c d h f g)
    {P Q : ℝ} {range : ℝ → Prop}
    (hv : ∀ i j, Sign i → Sign j → ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → range x →
      P*x^8 ≤ (t.build v p.cash i j).val x z)
    (hw : ∀ i j, Sign i → Sign j → ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → range x →
      Q*x^8 ≤ (t.build w q.cash i j).val x z) (u z : ℝ) (hr : range |u|) :
    (1/priceScale)*blend a b P Q * u^8 ≤ localTerm t W c d h f g u z + blend a b p.fee q.fee := by
  obtain ⟨i,hi,hx⟩ := choose_sign u
  obtain ⟨j,hj,hy⟩ := choose_sign z
  have hp := (blend_mono hh.na hh.nb (hv i j hi hj |u| |z| (abs_nonneg _) (abs_nonneg _) hr)
    (hw i j hi hj |u| |z| (abs_nonneg _) (abs_nonneg _) hr)).trans
      (hh.comparison_le p q i j (abs_nonneg _) (abs_nonneg _))
  have hk := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 1/priceScale by positivity)
  rw [comparison_eq t W c d h f g a b |u| |z| p q hi hj (abs_nonneg u) (abs_nonneg z),←hx,←hy] at hk
  have he : |u|^8=u^8 := by rw [show 8=2*4 from rfl,pow_mul,pow_mul,sq_abs]
  rw [he] at hk
  refine le_trans (le_of_eq ?_) hk
  unfold blend
  ring

theorem Bounds.local_ok (hh : Bounds a b v w t W c d h f g)
    (hv : PerNode t v p) (hw : PerNode t w q) (u z : ℝ) :
    0 ≤ localTerm t W c d h f g u z + blend a b p.fee q.fee := by
  have hp : (1/priceScale)*blend a b 0 0 * u^8 ≤ _ :=
    hh.local_ge (p:=p) (q:=q) (P:=0) (Q:=0) (range:=fun _ => True)
      (by simpa only [zero_mul,true_implies] using hv) (by simpa only [zero_mul,true_implies] using hw) u z trivial
  simpa [blend] using hp

end Impact.Rank
