import Impact.Rank.Book

/-!
All projections use the same mesh and the same list of adjoints.
The six changed fields need their own polynomial test.
The adjoint and change-of-variable tests are definitionally identical.
-/
namespace Impact.Rank

structure Focus where
  level : ℕ
  first : Rail
  second : Rail
  fee : ℕ
  r1 : ℤ
  r2 : ℤ

def Site.refocus (x : Site) (a : Focus) : Site :=
  ⟨x.z, x.power, x.impact, a.level, a.first, a.second, a.fee,
    a.r1, a.r2, x.basis, x.entry⟩

theorem Checked.reuse {Q : List Basis} {l r : Site} (h : Checked Q l r)
    (a b : Focus) (w : clear (l.refocus a) (r.refocus b) = true) :
    Checked Q (l.refocus a) (r.refocus b) :=
  ⟨w, h.2.1, h.2.2⟩

end Impact.Rank
