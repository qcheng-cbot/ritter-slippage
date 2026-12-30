import Impact.Choice.Levels
import Impact.Illustration
/-! Motion of the winning levels including the zero root. We will use
the separation of a same-sign pair multiplied by the square of a
possibly much larger, opposite-sign root. -/
noncomputable section
open Set
namespace Impact.Mesh
open Choice
variable {a b c y q v w u p δ : ℝ}

def Active (y q δ r : ℝ) :=
  |r| ≤ 24 ∧ ∃ Y Q, Wins Y Q r ∧ |Y-y| ≤ δ ∧ |Q-q| ≤ δ

theorem Active.rev {r : ℝ} (h : Active y q δ r) : Active (-y) (-q) δ (-r) := by
  obtain ⟨hb,Y,Q,hr,hy,hq⟩ := h
  exact ⟨(abs_neg _).trans_le hb,-Y,-Q,hr.reverse,
    by rwa [neg_sub_neg,abs_sub_comm],by rwa [neg_sub_neg,abs_sub_comm]⟩

theorem near {x z : ℝ} (h : |x-y| ≤ δ) (k : |z-y| ≤ δ) : x-z ≤ 2*δ := by
  linarith only [(abs_le.mp h).2,(abs_le.mp k).1]

theorem basic (h : Wins y q a) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    0 ≤ threshold*(b^2+2*a^2+1)+y ∧ q ≤ 2*threshold*a^3 := by
  have hc := h.cubic
  rw [abs_of_nonneg ha] at hc
  rcases ha.eq_or_lt with he|hp
  · subst a
    have ht := h b
    simp only [H,abs_of_pos hb,abs_zero] at ht
    have hq : q = 0 := by simpa using hc
    rw [hq] at ht
    refine ⟨nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos hb),by simp [hq]⟩
    linarith only [ht]
  · have ht := h.curve hp
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) Ritter.strict_pos.le
    constructor
    · linarith only [he,ht]
    · linarith only [mul_nonneg ha ht,hc]

theorem sep (ha : Active y q δ a) (hb : Active y q δ b)
    (hp : 0 ≤ a) (hab : a ≤ b) (hq : 0 < b) :
    (b-a)*b^2 ≤ 10000*δ ∧
      ∀ c, b ≤ c → Active y q δ (-c) → (b-a)*c^2 ≤ 10000*δ := by
  obtain ⟨_,Y,Q,h,hY,hQ⟩ := ha
  obtain ⟨hB,V,W,k,hV,hW⟩ := hb
  have hd := (abs_nonneg _).trans hY
  have ht := basic h hp hab hq
  have ep := h.cubic
  have eq := k.cubic
  rw [abs_of_nonneg hp] at ep
  rw [abs_of_pos hq] at eq hB
  have dir : (b-a)*(4*threshold*(b^2+a*b+a^2)+2*(threshold+Y)) ≤ 98*δ := by
    linarith only [ep,eq,near hQ hW,mul_le_mul_of_nonneg_left (near hY hV) hq.le,
      mul_le_mul_of_nonneg_right hB hd]
  have T : 1/50 < threshold := lt_trans (by norm_num) Illustration.lower
  have hh := sub_nonneg.mpr hab
  have h3 := mul_nonneg (mul_nonneg hp hq.le) Ritter.strict_pos.le
  constructor
  · have e : 2*threshold*b^2 ≤ 4*threshold*(b^2+a*b+a^2)+2*(threshold+Y) := by
      linarith only [ht.1,h3]
    have e' := mul_le_mul_of_nonneg_left e hh
    linarith only [mul_le_mul_of_nonneg_right T.le (mul_nonneg hh (sq_nonneg b)),hd,dir,e']
  · intro c hc hr
    obtain ⟨hC,U,P,i,hU,hP⟩ := hr
    have hpos := hq.trans_le hc
    rw [abs_neg,abs_of_pos hpos] at hC
    have er := i.cubic
    rw [abs_neg,abs_of_pos hpos] at er
    have j : 2*c*(threshold-Y)+2*threshold*c^3 ≤ 98*δ := by
      have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (hab.trans hc) 3)
        Ritter.strict_pos.le
      linarith only [er,near hP hQ,ht.2,m,mul_le_mul_of_nonneg_left (near hU hY) hpos.le,
        mul_le_mul_of_nonneg_right hC hd]
    have bound : 2*(threshold-Y)*(b-a)+2*threshold*c^2*(b-a) ≤ 98*δ := by
      apply le_of_mul_le_mul_left _ hpos
      linarith only [mul_le_mul_of_nonneg_right j hh,
        mul_le_mul_of_nonneg_right (show b-a ≤ c by linarith only [hp,hc]) hd]
    have j' : 2*(threshold+Y)*(b-a) ≤ 98*δ := by
      have nr : 0 ≤ 4*threshold*(b^2+a*b+a^2) := by positivity
      linarith only [dir,mul_nonneg hh nr]
    linarith only [mul_le_mul_of_nonneg_right T.le (mul_nonneg hh (sq_nonneg c)),hd,
      mul_nonneg Ritter.strict_pos.le hh,bound,j']

end Impact.Mesh
