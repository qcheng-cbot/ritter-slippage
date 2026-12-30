import Impact.Gap.Rectangles
/-! From verified rows to the base graph comparison. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

def Run.build {L : List Node} (h : Run L) : Certificate 0 (Fin L.length) where
  a i := density (L.get i)
  p := profile.p
  f := fun t => ell t*profile.f t
  g := fun t => ell (1-t)*profile.g t
  H := rowH L
  T := rowD L
  C := rowC L
  k := K/J
  positive := profile.pos
  cp := profile.cp
  left := profile.left
  right := profile.right
  split := h.split
  point := h.point
  edges := h.edge
  graph := h.graph_ok

end Panels
end Impact.Gap
