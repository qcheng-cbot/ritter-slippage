import Impact.Rank.Cone
/-! Exterior supports and individual affine constraints for the disk cover. -/
namespace Impact.Rank

def scale : ℕ := 400000

noncomputable section

def Dir.rate (d : Dir) := (d.c:ℝ)/(scale:ℝ)^2
def Dir.proj (d : Dir) (x y : ℝ) := d.dot x y / scale

def Outside (c v f : ℝ) := ∀ m : ℝ, 0 ≤ m → m ≤ 2/5 ∨ 10000000 ≤ m →
  2*m*v ≤ f+c*m^2

def Span (c v f : ℝ) (l h : ℕ) := ((l:ℝ)+h)*v ≤ f+c*l*h

variable {f : ℝ}

theorem Dir.flip (d : Dir) {x y : ℝ} (h : d.gives x y f) : d.gives (-x) (-y) f := by
  have he : d.dot (-x) (-y) = -d.dot x y := by unfold dot;ring
  unfold gives
  rw [he,neg_sq]
  exact h

end
end Impact.Rank
