import Impact.Rank.Packed
import Impact.Rank.Quartic
/-! Reduction to signed homogeneous forms in the absolute value of the real cube root. -/
namespace Impact.Rank

structure Radial where
  d : ℤ
  a0 : ℤ
  a3 : ℤ
  b0 : ℤ
  b5 : ℤ
  c0 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c8 : ℤ

namespace Radial
open Packed
variable (f : Radial)
noncomputable def A (x : ℝ) := f.a0 + f.a3*x^3
noncomputable def B (x : ℝ) := f.b0 + f.b5*x^5
noncomputable def C (x : ℝ) := f.c0 + f.c3*x^3 + f.c4*x^4 + f.c5*x^5 + f.c8*x^8

noncomputable def val (x z : ℝ) := f.d*z^4 + f.A x * z^2 + f.B x * z + f.C x

def mkA (n p : Packed) :=
  ((coeff f.a0).mul (p.pow 4)).add ((coeff f.a3).mul ((n.pow 3).mul (p.pow 1)))

def mkB (n p : Packed) :=
  ((coeff f.b0).mul (p.pow 5)).add ((coeff f.b5).mul (n.pow 5))

def mkC (n p : Packed) :=
  (((((coeff f.c0).mul (p.pow 8)).add ((coeff f.c3).mul ((n.pow 3).mul (p.pow 5)))).add
    ((coeff f.c4).mul ((n.pow 4).mul (p.pow 4)))).add
    ((coeff f.c5).mul ((n.pow 5).mul (p.pow 3)))).add ((coeff f.c8).mul (n.pow 8))

def mkF (d a c : Packed) := (((coeff 4).mul d).mul c).sub (a.pow 2)

def mkS (d a c : Packed) := (a.pow 2).add (((coeff 12).mul d).mul c)

def mkQ (d a b c p : Packed) :=
  (((((coeff 27).mul d).mul (b.pow 2)).mul (p.pow 2)).add
    ((coeff 2).mul (a.pow 3))).sub ((((coeff 72).mul d).mul a).mul c)

def mkE (s q : Packed) := ((coeff 4).mul (s.pow 3)).sub (q.pow 2)

def accept (k : ℕ) (n p : Packed) : Bool :=
  let d := coeff f.d
  let a := f.mkA n p
  let b := f.mkB n p
  let c := f.mkC n p
  let q := mkQ d a b c p
  let e := mkE (mkS d a c) q
  c.test k 8 &&
    (if f.d == 0 then a.test k 4 && b.test k 5 else
    (((a.test k 4 || (mkF d a c).test k 8) &&
      (b.test k 5 || q.neg.test k 12 || e.test k 24)) ||
      (b.test k 5 && q.test k 12 && e.neg.test k 24)))

variable {k : ℕ} {u v x r : ℝ} {n p : Packed}

theorem buildA (hn : Holds k u v 1 n (x*r)) (hp : Holds k u v 1 p r) :
    Holds k u v 4 (f.mkA n p) (f.A x * r^4) := by
  have h := ((Holds.cn k u v f.a0).mul (hp.pow 4)).add
    ((Holds.cn k u v f.a3).mul ((hn.pow 3).mul (hp.pow 1)))
  convert h using 1
  unfold A
  ring

theorem buildB (hn : Holds k u v 1 n (x*r)) (hp : Holds k u v 1 p r) :
    Holds k u v 5 (f.mkB n p) (f.B x * r^5) := by
  have h := ((Holds.cn k u v f.b0).mul (hp.pow 5)).add
    ((Holds.cn k u v f.b5).mul (hn.pow 5))
  convert h using 1
  unfold B
  ring

theorem buildC (hn : Holds k u v 1 n (x*r)) (hp : Holds k u v 1 p r) :
    Holds k u v 8 (f.mkC n p) (f.C x * r^8) := by
  have h := (((((Holds.cn k u v f.c0).mul (hp.pow 8)).add
    ((Holds.cn k u v f.c3).mul ((hn.pow 3).mul (hp.pow 5)))).add
    ((Holds.cn k u v f.c4).mul ((hn.pow 4).mul (hp.pow 4)))).add
    ((Holds.cn k u v f.c5).mul ((hn.pow 5).mul (hp.pow 3)))).add
    ((Holds.cn k u v f.c8).mul (hn.pow 8))
  convert h using 1
  unfold C
  ring

theorem buildF {D A C : ℝ} {d a c : Packed} (hd : Holds k u v 0 d D)
    (ha : Holds k u v 4 a (A*r^4)) (hc : Holds k u v 8 c (C*r^8)) :
    Holds k u v 8 (mkF d a c) ((4*D*C-A^2)*r^8) := by
  have h := (((Holds.cn k u v 4).mul hd).mul hc).sub (ha.pow 2)
  convert h using 1
  push_cast
  ring

theorem buildS {D A C : ℝ} {d a c : Packed} (hd : Holds k u v 0 d D)
    (ha : Holds k u v 4 a (A*r^4)) (hc : Holds k u v 8 c (C*r^8)) :
    Holds k u v 8 (mkS d a c) (Quartic.S D A C*r^8) := by
  have h := (ha.pow 2).add (((Holds.cn k u v 12).mul hd).mul hc)
  convert h using 1
  unfold Quartic.S
  push_cast
  ring

theorem buildQ {D A B C : ℝ} {d a b c : Packed} (hd : Holds k u v 0 d D)
    (ha : Holds k u v 4 a (A*r^4)) (hb : Holds k u v 5 b (B*r^5))
    (hc : Holds k u v 8 c (C*r^8)) (hp : Holds k u v 1 p r) :
    Holds k u v 12 (mkQ d a b c p) (Quartic.Q D A B C*r^12) := by
  have h := (((((Holds.cn k u v 27).mul hd).mul (hb.pow 2)).mul (hp.pow 2)).add
    ((Holds.cn k u v 2).mul (ha.pow 3))).sub ((((Holds.cn k u v 72).mul hd).mul ha).mul hc)
  convert h using 1
  unfold Quartic.Q
  push_cast
  ring

theorem buildE {D A B C : ℝ} {s q : Packed}
    (hs : Holds k u v 8 s (Quartic.S D A C*r^8))
    (hq : Holds k u v 12 q (Quartic.Q D A B C*r^12)) :
    Holds k u v 24 (mkE s q) (Quartic.disc D A B C*r^24) := by
  have h := ((Holds.cn k u v 4).mul (hs.pow 3)).sub (hq.pow 2)
  convert h using 1
  unfold Quartic.disc
  push_cast
  ring

theorem take_sign {d : ℕ} {w : Packed} {a : ℝ} (h : Holds k u v d w (a*r^d))
    (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : w.test k d = true) :
    0 ≤ a := nonneg_of_mul_nonneg_left (h.nonneg hu hv ht) (by positivity)

theorem take_neg {d : ℕ} {w : Packed} {a : ℝ} (h : Holds k u v d w (a*r^d))
    (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : w.neg.test k d = true) :
    a ≤ 0 := by
  have hh := h.neg.nonneg hu hv ht
  rw [←neg_mul] at hh
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_left hh (by positivity))

theorem verify (hd : 0 ≤ f.d) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hn : Holds k u v 1 n (x*r)) (hp : Holds k u v 1 p r) (ht : f.accept k n p = true)
    (z : ℝ) (hz : 0 ≤ z) : 0 ≤ f.val x z := by
  have hd' := Holds.cn k u v f.d
  have ha := f.buildA hn hp
  have hb := f.buildB hn hp
  have hc := f.buildC hn hp
  have hf := buildF hd' ha hc
  have hq := buildQ hd' ha hb hc hp
  have he := buildE (buildS hd' ha hc) hq
  rcases hd.eq_or_lt with he|hd
  · simp only [accept,←he,beq_self_eq_true,if_true,Bool.and_eq_true] at ht
    have h₁ := take_sign ha hr hu hv ht.2.1
    have h₂ := take_sign hb hr hu hv ht.2.2
    have h₃ := take_sign hc hr hu hv ht.1
    unfold val
    rw [←he,Int.cast_zero]
    positivity
  simp only [accept,beq_iff_eq,if_neg hd.ne',Bool.and_eq_true,Bool.or_eq_true] at ht
  apply Quartic.positive (by exact_mod_cast hd) _ hz
  refine ⟨take_sign hc hr hu hv ht.1,?_⟩
  rcases ht.2 with ⟨hl,hh⟩|⟨⟨hl,hh⟩,he'⟩
  · left
    refine ⟨hl.imp (take_sign ha hr hu hv) (take_sign hf hr hu hv),?_⟩
    rcases hh with (hh|hh)|hh
    · exact .inl (take_sign hb hr hu hv hh)
    · exact .inr (.inl (take_neg hq hr hu hv hh))
    · exact .inr (.inr (take_sign he hr hu hv hh))
  exact .inr ⟨take_sign hb hr hu hv hl,take_sign hq hr hu hv hh,take_neg he hr hu hv he'⟩
end Radial
end Impact.Rank
