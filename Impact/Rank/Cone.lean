import Impact.Basic

/-! A finite angular test for a quadratic bound. Coordinates of the
sector endpoints can be arbitrary integers and need not be normalized. -/
namespace Impact.Rank

structure Endpt where
  a : ℤ
  b : ℤ

structure Dir where
  a : ℤ
  b : ℤ
  c : ℕ

def Endpt.cross (p : Endpt) (x y : ℝ) := (p.a:ℝ)*y-p.b*x

def Dir.dot (d : Dir) (x y : ℝ) := (d.a:ℝ)*x+d.b*y

def Dir.edge (d : Dir) (p q : Endpt) :=
  (d.a*p.a+d.b*p.b)*(d.a*q.a+d.b*q.b) - d.c*(p.a*q.a+p.b*q.b)

def Dir.covers (d : Dir) (p q : Endpt) : Bool :=
  decide (0 < d.c) && decide (p.b*q.a < p.a*q.b) &&
  decide (0 ≤ d.edge p p) && decide (0 ≤ d.edge p q) && decide (0 ≤ d.edge q q)

def Dir.gives (d : Dir) (x y e : ℝ) := (d.dot x y)^2 ≤ d.c*e

noncomputable section
variable {x y e : ℝ} {p q : Endpt} {d : Dir}

theorem Dir.enough (hc : d.covers p q = true)
    (hl : 0 ≤ p.cross x y) (hr : q.cross x y ≤ 0) (h : d.gives x y e) :
    x^2+y^2 ≤ e := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hc,ho⟩,hp⟩,hq⟩,hh⟩ := hc
  have hc' : 0 < (d.c:ℝ) := by exact_mod_cast hc
  let u := -q.cross x y
  let v := p.cross x y
  let l := (p.a:ℝ)*q.b-p.b*q.a
  have hL : 0 < l := sub_pos.mpr (by exact_mod_cast ho)
  have hu : 0 ≤ u := neg_nonneg.mpr hr
  have hv : 0 ≤ v := hl
  have hi : 0 ≤ (d.edge p p:ℝ) := by exact_mod_cast hp
  have hj : 0 ≤ (d.edge p q:ℝ) := by exact_mod_cast hq
  have hk : 0 ≤ (d.edge q q:ℝ) := by exact_mod_cast hh
  have he : l^2 * (d.dot x y ^ 2 - d.c*(x^2+y^2)) =
      (d.edge p p:ℝ)*u^2 + 2*(d.edge p q:ℝ)*u*v + (d.edge q q:ℝ)*v^2 := by
    unfold u v l edge dot Endpt.cross
    push_cast
    ring
  have ha : 0 ≤ d.dot x y ^ 2 - d.c*(x^2+y^2) :=
    nonneg_of_mul_nonneg_right (he.symm ▸ (by positivity : 0 ≤
      (d.edge p p:ℝ)*u^2 + 2*(d.edge p q:ℝ)*u*v + (d.edge q q:ℝ)*v^2)) (by positivity)
  exact le_of_mul_le_mul_left ((sub_nonneg.mp ha).trans h) hc'

def right : Endpt := ⟨1,0⟩
def left : Endpt := ⟨-1,0⟩

def Fence (p : Endpt) (x y e : ℝ) : Prop :=
  0 ≤ p.cross x y → left.cross x y ≤ 0 → x^2+y^2 ≤ e

theorem Fence.step (hc : d.covers p q = true) (h : d.gives x y e)
    (hf : Fence q x y e) : Fence p x y e := by
  intro hl hr
  rcases le_total (q.cross x y) 0 with hq|hq
  · exact d.enough hc hl hq h
  exact hf hq hr

theorem Fence.last (hc : d.covers p left = true) (h : d.gives x y e) :
    Fence p x y e := fun hl hr => d.enough hc hl hr h

theorem Fence.finish (hp : Fence right x y e) (hn : Fence right (-x) (-y) e) :
    x^2+y^2 ≤ e := by
  rcases le_total 0 y with h|h
  · exact hp (by simpa [right,Endpt.cross]) (by simpa [left,Endpt.cross])
  simpa using hn (by simpa [right,Endpt.cross]) (by simpa [left,Endpt.cross])

end
end Impact.Rank
