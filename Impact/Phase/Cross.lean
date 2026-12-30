import Impact.Phase.Patch
/-! Two comparisons of local prices. Only the signs entering the trade
are compared when the share changes. Dividing by both increments of the
root and rate branches produces the same coefficient for each potential. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Strict Choice
open Relax hiding cut reflect

def coeff (a b : ℝ → ℝ) (c r t : ℝ) := (cut c r t)^2 / (a t + b t)
def squareOf (a : ℝ → ℝ) (t : ℝ) := (a t)^2

def test (a b x z : ℝ → ℝ) (c r h t : ℝ) :=
  coeff a b c r t * diff (past z) h t +
  coeff (squareOf a) (squareOf b) c r t * diff (future x) h t

def crossCost (l M K : ℝ) := (2*M*K*(3*M)+K*(3*M))/(l^2*l)

variable {m : ℝ → Mix} {a b : ℝ → ℝ} {L c R d l M K t u r h : ℝ}

theorem cross_error {x y z v A B H I : ℝ} (hx : |x-y| ≤ A) (hy : |z-v| ≤ B)
    {dy dq : ℝ} (hd : |dy| ≤ H) (he : |dq| ≤ I) :
    |(x*dy+z*dq)-(y*dy+v*dq)| ≤ A*H+B*I := by
  rw [show x*dy+z*dq-(y*dy+v*dq)=(x-y)*dy+(z-v)*dq by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hd (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hy he (abs_nonneg _) ((abs_nonneg _).trans hy))

theorem Patch.cross (p : Patch m a b L c R d l M K) (ht : t ∈ win c (2*R))
    (hu : u ∈ win c (2*R))
    (hs : Active (m t) (a t) (b t) (past (Z m) t+L) (future (X m) t))
    (hw : Active (m u) (a u) (b u) (past (Z m) u+L) (future (X m) u)) :
    (share m u-share m t) * (((a t)^2+(b t)^2)*(past (Z m) u-past (Z m) t)
      + (a t+b t)*(future (X m) u-future (X m) t)) ≤
      |share m u-share m t| *((2*M*K*(3*M)+K*(3*M))*(rad (u-t)*rad (u-t))) := by
  have h1 := pot' p.z (p.mem ht) (p.mem hu)
  have h2 := pot p.x (p.mem ht) (p.mem hu)
  rw [abs_sub_comm] at h1 h2
  have ha := p.plus.pos_at u
  have hb := p.minus.pos_at t
  unfold share
  rcases le_total (m t).buy.d (m u).buy.d with H|H
  · rw [abs_of_nonneg (sub_nonneg.mpr H)]
    rcases H.eq_or_lt with e|e
    · rw [e,sub_self,zero_mul,zero_mul]
    have he := (hs.sell (by linarith only [hs.full,hw.full,e,(m u).sell.dn])).2.swap
      (hw.buy ((m t).buy.dn.trans_lt e)).2
    rw [billRate,billRate,abs_neg,abs_of_pos hb,abs_of_pos ha,add_sub_add_right_eq_sub] at he
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr e.le)
    have hx := cross_error (x:=a u^2+b t^2) (y:=a t^2+b t^2) (z:=a u+b t) (v:=a t+b t)
      (by rw [add_sub_add_right_eq_sub];exact p.plus.square.reg t u :
        |a u^2+b t^2-(a t^2+b t^2)| ≤ 2*M*K*rad (u-t))
      (by rw [add_sub_add_right_eq_sub];exact p.plus.reg t u :
        |a u+b t-(a t+b t)| ≤ K*rad (u-t)) h1 h2
    linarith only [he,(abs_le.mp hx).1]
  rw [abs_of_nonpos (sub_nonpos.mpr H)]
  rcases H.eq_or_lt with e|e
  · rw [e,sub_self,zero_mul,neg_zero,zero_mul]
  have he := (hs.buy ((m u).buy.dn.trans_lt e)).2.swap
    (hw.sell (by linarith only [hw.full,hs.full,e,(m t).sell.dn])).2
  rw [billRate,billRate,abs_neg,abs_of_pos (p.minus.pos_at u),abs_of_pos (p.plus.pos_at t),
    add_sub_add_right_eq_sub] at he
  rw [←neg_mul_neg ((m u).buy.d-(m t).buy.d)]
  apply mul_le_mul_of_nonneg_left _ (neg_nonneg.mpr (sub_nonpos.mpr e.le))
  have hx := cross_error (x:=a t^2+b u^2) (y:=a t^2+b t^2) (z:=a t+b u) (v:=a t+b t)
    (by rw [add_sub_add_left_eq_sub];exact p.minus.square.reg t u :
      |a t^2+b u^2-(a t^2+b t^2)| ≤ 2*M*K*rad (u-t))
    (by rw [add_sub_add_left_eq_sub];exact p.minus.reg t u :
      |a t+b u-(a t+b t)| ≤ K*rad (u-t)) h1 h2
  linarith only [he,(abs_le.mp hx).2]

theorem normalized {A B C D Y Q p e k : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hd : 0 < D) (hd' : D ≤ A*B) (he : 0 ≤ e) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (h : p*(A*Y+B*Q) ≤ |p| *(C*e)) (hc : 0 ≤ C) :
    p*(k^2/B*Y + k^2/A*Q) ≤ C/D*e*|p| := by
  have hi : k^2 ≤ 1 := by nlinarith
  have hh : k^2/(A*B) ≤ 1/D := by
    rw [div_le_div_iff₀ (by positivity) hd,one_mul]
    exact (mul_le_of_le_one_left hd.le hi).trans hd'
  calc
    _ = k^2/(A*B)*(p*(A*Y+B*Q)) := by field_simp
    _ ≤ k^2/(A*B)*(|p| *(C*e)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 1/D*(|p| *(C*e)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem crossCost_pos (hl : 0 < l) (hm : 0 < M) (hk : 0 < K) :
    0 < crossCost l M K := by unfold crossCost;positivity

theorem nearby (hR : 0 < R) (hr : r ≤ R) (ht : t ∈ win c r)
    (hh : 0 ≤ h) (h' : h ≤ r) : t+h ∈ win c (2*R) :=
  ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem Patch.test_ae (p : Patch m a b L c R d l M K) (hr : 0 < r) (hr' : r ≤ R)
    (hh : 0 < h) (h' : h ≤ r) :
    ∀ᵐ t : ℝ, diff (share m) h t * test a b (X m) (Z m) c r h t ≤
      crossCost l M K * h^(3/2:ℝ) * changes (share m) c r h t := by
  have hl := p.plus.low
  have hm := p.plus.high
  have hk := p.plus.pos
  have hw := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae p.ok
  filter_upwards [p.ok,hw] with t hs hu
  by_cases ht : cut c r t = 0
  · simp only [test,coeff,ht,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_div,zero_mul,add_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (crossCost_pos hl hm hk).le (by positivity)) (changes_nn _ _ _ _ _)
  have hi := outside hr ht
  have ht' := win_mono (show r ≤ 2*R by linarith) hi
  have hu' := nearby p.radius hr' hi hh.le h'
  have hc := p.cross ht' hu' (hs ht') (hu hu')
  rw [add_sub_cancel_left,rad_sq hh] at hc
  have ha : l^2 ≤ a t^2+b t^2 := (p.plus.square.span t).1.trans
    (le_add_of_nonneg_right (sq_nonneg _))
  have hb : l ≤ a t+b t := (p.plus.span t).1.trans (le_add_of_nonneg_right (p.minus.pos_at t).le)
  rw [changes,indicator_of_mem hi]
  exact normalized ((sq_pos_of_pos hl).trans_le ha) (hl.trans_le hb)
    (by positivity : 0 < l^2*l) (mul_le_mul ha hb hl.le ((sq_pos_of_pos hl).le.trans ha))
    (by positivity) (cut_nn _ _ _) (cut_le _ _ _) hc (by positivity)

end Impact.Phase

