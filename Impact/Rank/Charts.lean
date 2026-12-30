import Impact.Rank.Radial

/-! Projective changes of variable, including an infinite right endpoint.
The optional intermediate fractions are hints. Coverage is a theorem. -/
namespace Impact.Rank
open Packed

def affine (k a b : ℕ) := ((coeff b).mul (X k)).add ((coeff a).mul Y)
theorem affine_ok (k a b : ℕ) (u v : ℝ) :
    Holds k u v 1 (affine k a b) (b*u+a*v) := by
  simpa only [Int.cast_natCast] using (((Holds.cn k u v b).mul (Holds.left k u v)).add
    ((Holds.cn k u v a).mul (Holds.right k u v)))

def segment (k l d h e : ℕ) (check : Packed → Packed → Bool) : Bool :=
  decide (e*l < d*h) && check (affine k l h) (affine k d e)

theorem segment_ok {k l d h e : ℕ} {x : ℝ} {check : Packed → Packed → Bool}
    (hl : l ≤ (d:ℝ)*x) (hh : (e:ℝ)*x ≤ h) (ht : segment k l d h e check = true) :
    ∃ (u v r : ℝ) (n p : Packed), 0 ≤ u ∧ 0 ≤ v ∧ 0 < r ∧
      Holds k u v 1 n (x*r) ∧ Holds k u v 1 p r ∧ check n p = true := by
  let u := d*x-l
  let v := h-e*x
  simp only [segment,Bool.and_eq_true,decide_eq_true_eq] at ht
  refine ⟨u,v,e*u+d*v,_,_,sub_nonneg.mpr hl,sub_nonneg.mpr hh,?_,?_,
    affine_ok k d e u v,ht.2⟩
  · have h : (e:ℝ)*l < (d:ℝ)*h := by exact_mod_cast ht.1
    unfold u v
    linarith only [h]
  have ha : x*(e*u+d*v) = h*u+l*v := by unfold u v;ring
  rw [ha]
  exact affine_ok k l h u v

namespace Radial

def width (l d h e : ℕ) := 408 + 24 * (l+d+h+e+1).log2

def step (f : Radial) (l d h e : ℕ) : Bool :=
  let k := width l d h e
  segment k l d h e (f.accept k)

def cover (f : Radial) (l d h e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => f.step l d h e
  | fuel+1, hint =>
    if hint == 0 then f.step l d h e
    else
      let m := hint%65536
      let n := hint/65536%65536
      f.step l d m n && cover f m n h e fuel (hint/4294967296)

variable {l d h e : ℕ} {x : ℝ} {f : Radial}

theorem step_ok (hd : 0 ≤ f.d)
    (hl : l ≤ (d:ℝ)*x) (hh : (e:ℝ)*x ≤ h) (ht : f.step l d h e = true)
    (z : ℝ) (hz : 0 ≤ z) : 0 ≤ f.val x z := by
  obtain ⟨u,v,r,n,p,hu,hv,hr,hn,hp,hw⟩ := segment_ok hl hh ht
  exact f.verify hd hr hu hv hn hp hw z hz

theorem cover_ok {fuel hint : ℕ} (hd : 0 ≤ f.d)
    (hl : l ≤ (d:ℝ)*x) (hh : (e:ℝ)*x ≤ h) (ht : f.cover l d h e fuel hint = true)
    (z : ℝ) (hz : 0 ≤ z) : 0 ≤ f.val x z := by
  induction fuel generalizing l d hint with
  | zero => exact step_ok hd hl hh ht z hz
  | succ fuel ih =>
    rw [cover] at ht
    split at ht
    · exact step_ok hd hl hh ht z hz
    rw [Bool.and_eq_true] at ht
    rcases le_total (↑(hint/65536%65536 : ℕ)*x) (↑(hint%65536 : ℕ) : ℝ) with he|he
    · exact step_ok hd hl he ht.1 z hz
    exact ih he ht.2

def full (f : Radial) (hint : ℕ) := decide (0 ≤ f.d) && f.cover 0 1 1 0 64 hint
theorem full_ok {hint : ℕ} (ht : f.full hint = true) (hx : 0 ≤ x)
    (z : ℝ) (hz : 0 ≤ z) : 0 ≤ f.val x z := by
  simp only [full,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact cover_ok ht.1 (by simpa) (by simp) ht.2 z hz

end Radial
end Impact.Rank
