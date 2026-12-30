import Impact.Rank.TimePack

/-! Tests in the fourth root of calendar time. The original fields are
linear in time, the enclosures are linear in its three-quarter power. -/
namespace Impact.Rank
open Gap Gap.Panels Packed

def fence (k d : ℕ) (a b c : Packed) :=
  (b.sub a).test k d && (c.sub b).test k d

def band3 (k l r : ℕ) (w z n m b : Packed) (i j : ℤ) (p q : Rail) :=
  fence k 139 ((cubic l r w z p.lo q.lo).mul m)
    ((line l r w n i j).mul b) ((cubic l r w z p.hi q.hi).mul m)

def pane (k : ℕ) (l r : Site) (w z : Packed) : Bool :=
  let y := w.sc T
  let n := z.pow 4
  let z3 := z.pow 3
  let q := (y.pow 4).sub n
  let p := shape n q
  let b := weight n q
  let d := delta l.z r.z w
  let e := diff3 l.z r.z w
  let f := b.mul e
  let a := f.sc fieldScale
  let o := (p.pow 2).mul (y.pow 52)
  let o3 := o.mul (y.pow 3)
  let m := (((p.mul (y.pow 92)).sc (10^10)).mul d)
  let sl := (((b.mul (line l.z r.z w n l.fee r.fee)).mul (y.pow 120)).sc (10^30)).mul e
  let lo := ((cubic l.z r.z w z3 l.level r.level).mul (o.mul (p.pow 3))).mul d
  fence k 135 ((cubic l.z r.z w z3 l.power.lo r.power.lo).mul o) a
    ((cubic l.z r.z w z3 l.power.hi r.power.hi).mul o) &&
  fence k 138 ((cubic l.z r.z w z3 l.impact.lo r.impact.lo).mul o3) (a.mul z3)
    ((cubic l.z r.z w z3 l.impact.hi r.impact.hi).mul o3) &&
  (sl.sub lo).test k 259 &&
  band3 k l.z r.z w z3 n m f l.r1 r.r1 l.first r.first &&
  band3 k l.z r.z w z3 n m f l.r2 r.r2 l.second r.second

def clear (l r : Site) : Bool :=
  let k := 7200
  pane k l r (both k) (affine k l.z r.z)

noncomputable section
variable {k d l r : ℕ} {u v t x a b c : ℝ} {p q f w n z m : Packed}

theorem fence_ok (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : Holds k u v d p a)
    (hb : Holds k u v d q b) (hc : Holds k u v d f c) (ht : fence k d p q f = true) :
    a ≤ b ∧ b ≤ c := by
  rw [fence,Bool.and_eq_true] at ht
  exact ⟨sub_nonneg.mp ((hb.sub ha).nonneg hu hv ht.1),
    sub_nonneg.mp ((hc.sub hb).nonneg hu hv ht.2)⟩

theorem band3_ok {i j : ℤ} {L R : Rail}
    (h : Window l r t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : Holds k u v 1 w 1) (hz : Holds k u v 3 z ((cubeScale:ℝ)*pow34 t))
    (hn : Holds k u v 4 n ((T:ℝ)^4*t))
    (hm : Holds k u v 136 m a) (hf : Holds k u v 135 f b)
    (ht : band3 k l r w z n m f i j L R = true) (ha : 0 < a)
    (he : span3 l r * x*a = span l r*arc l r t i j*b) :
    Fits (leftW l r t) (rightW l r t) L R x := by
  have hh := fence_ok hu hv ((cubic_ok h hw hz _ _).mul hm)
    ((line_ok h hw hn _ _).mul hf) ((cubic_ok h hw hz _ _).mul hm) ht
  have hp := mul_pos (span3_pos h.ord) ha
  rw [fits_iff]
  change lineW l r t L.lo R.lo ≤ x ∧ x ≤ lineW l r t L.hi R.hi
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [hh.1,hh.2,he]

end
end Impact.Rank
