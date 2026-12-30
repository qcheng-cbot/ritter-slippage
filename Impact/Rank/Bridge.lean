import Impact.Rank.BasisSound
/-! Multiply the certified adjoint intervals by the three-quarter power
of time and enclose the resulting products in the new coordinates. -/
namespace Impact.Rank
open Gap Gap.Panels Packed

def railTest (k l r : ℕ) (w z n c d : Packed) (x y a b : Rail) :=
  (((line l r w n x.lo y.lo).mul c).sub ((cubic l r w z a.lo b.lo).mul d)).test k 10 &&
  (((cubic l r w z a.hi b.hi).mul d).sub ((line l r w n x.hi y.hi).mul c)).test k 10

def allRails (k l r : ℕ) (w z n c d : Packed) :
    List Duo → List Duo → List Duo → List Duo → Bool
  | [],[],[],[] => true
  | x::xs,y::ys,a::as',b::bs =>
    railTest k l r w z n c d x.1 y.1 a.1 b.1 &&
    railTest k l r w z n c d x.2 y.2 a.2 b.2 &&
    allRails k l r w z n c d xs ys as' bs
  | _,_,_,_ => false

def bridge (l r : Site) :=
  let k := 440
  let w := both k
  let z := affine k l.z r.z
  let c := (z.pow 3).mul (diff3 l.z r.z w)
  let d := (((w.sc T).pow 3).mul (delta l.z r.z w))
  allRails k l.z r.z w (z.pow 3) (z.pow 4) c d l.entry r.entry l.basis r.basis

noncomputable section
variable {k l r : ℕ} {u v t : ℝ} {w z n c d : Packed}

structure RailForms (k l r : ℕ) (u v t : ℝ) (w z n c d : Packed) : Prop where
  win : Window l r t
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : Holds k u v 1 w 1
  hz : Holds k u v 3 z ((cubeScale:ℝ)*pow34 t)
  hn : Holds k u v 4 n ((T:ℝ)^4*t)
  hc : Holds k u v 6 c ((cubeScale:ℝ)*pow34 t*span3 l r)
  hd : Holds k u v 7 d ((T:ℝ)^3*span l r)

theorem RailForms.one (hf : RailForms k l r u v t w z n c d)
    {x y a b : Rail} {i : ℝ}
    (ht : railTest k l r w z n c d x y a b = true)
    (hp : Fits (west l r t) (east l r t) x y (fieldScale*(1*i))) :
    Fits (leftW l r t) (rightW l r t) a b (fieldScale*(pow34 t*i)) := by
  rw [railTest,Bool.and_eq_true] at ht
  have ha := line_ok hf.win hf.hw hf.hn
  have hb := cubic_ok hf.win hf.hw hf.hz
  have hl := sub_nonneg.mp ((((ha _ _).mul hf.hc).sub ((hb _ _).mul hf.hd)).nonneg hf.hu hf.hv ht.1)
  have hr := sub_nonneg.mp ((((hb _ _).mul hf.hd).sub ((ha _ _).mul hf.hc)).nonneg hf.hu hf.hv ht.2)
  rw [fits_iff] at hp ⊢
  rw [cube_eq] at hl hr
  unfold arc lineW at hl hr
  have h1 := hf.win.span_pos
  have h2 := span3_pos hf.win.ord
  have h3 := Tpos
  have h4 : 0 ≤ pow34 t := (Real.rpow_pos_of_pos hf.win.pos _).le
  have H : 0 < span l r*span3 l r*(T:ℝ)^3 := by positivity
  have he : 0 ≤ span l r*span3 l r*(T:ℝ)^3*pow34 t := mul_nonneg H.le h4
  constructor
  · apply le_of_mul_le_mul_left _ H
    linarith only [hl,mul_le_mul_of_nonneg_left hp.1 he]
  apply le_of_mul_le_mul_left _ H
  linarith only [hr,mul_le_mul_of_nonneg_left hp.2 he]

theorem RailForms.all (hf : RailForms k l r u v t w z n c d)
    {X Y A B : List Duo} {Q : List Basis}
    (ht : allRails k l r w z n c d X Y A B = true)
    (hp : Enclosed (west l r t) (east l r t) t 1 Q X Y) :
    Enclosed (leftW l r t) (rightW l r t) t (pow34 t) Q A B := by
  induction Q generalizing X Y A B with
  | nil =>
    cases X <;> cases Y <;> cases A <;> cases B <;> simp_all [Enclosed,allRails]
  | cons q qs ih =>
    cases X with
    | nil => simp [Enclosed] at hp
    | cons x xs =>
      cases Y with
      | nil => simp [Enclosed] at hp
      | cons y ys =>
        cases A with
        | nil => simp [allRails] at ht
        | cons a as' =>
          cases B with
          | nil => simp [allRails] at ht
          | cons b bs =>
            simp only [allRails,Bool.and_eq_true] at ht
            rw [Enclosed] at hp ⊢
            exact ⟨hf.one ht.1.1 hp.1,hf.one ht.1.2 hp.2.1,ih ht.2 hp.2.2⟩

theorem bridge_ok {l r : Site} {Q : List Basis}
    (h : Window l.z r.z t) (ht : bridge l r = true)
    (hp : Enclosed (west l.z r.z t) (east l.z r.z t) t 1 Q l.entry r.entry) :
    Enclosed (leftW l.z r.z t) (rightW l.z r.z t) t (pow34 t) Q l.basis r.basis := by
  obtain ⟨hl,hr⟩ := h.range (Real.rpow_pos_of_pos h.pos _ : 0 < fourth t) (root4 h.pos.le)
  obtain ⟨u,v,hu,hv,hw,hz⟩ := coordinates 440 h.ord hl hr
  have hy := hw.sc T
  rw [mul_one,Int.cast_natCast] at hy
  have hn := (pnq (root4 h.pos.le) hz hy).1
  have h3 := h.pow_three hz
  exact RailForms.all ⟨h,hu,hv,hw,h3,hn,h3.mul (diff3_ok hw _ _),
    (hy.pow 3).mul (delta_ok hw _ _)⟩ ht hp

end
end Impact.Rank
