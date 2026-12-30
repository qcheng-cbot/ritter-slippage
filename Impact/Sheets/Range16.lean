import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cc.Ray64V0
import Impact.Sheets.Cc.Ray65V0
import Impact.Sheets.Cc.Ray66V0
import Impact.Sheets.Cc.Ray67V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cc
theorem t64_0_cash : t64_0.afford sites t64_0pay = true := by decide +kernel
theorem hit64 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile64.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center64 (l:=1) (h:=1)
    (hp.span t64_0 t64_0pay t64_0_all t64_0_cash)) he
end Cc
namespace Cc
theorem t65_0_cash : t65_0.afford sites t65_0pay = true := by decide +kernel
theorem hit65 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile65.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center65 (l:=1) (h:=1)
    (hp.span t65_0 t65_0pay t65_0_all t65_0_cash)) he
end Cc
namespace Cc
theorem t66_0_cash : t66_0.afford sites t66_0pay = true := by decide +kernel
theorem hit66 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile66.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center66 (l:=1) (h:=1)
    (hp.span t66_0 t66_0pay t66_0_all t66_0_cash)) he
end Cc
namespace Cc
theorem t67_0_cash : t67_0.afford sites t67_0pay = true := by decide +kernel
theorem hit67 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile67.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center67 (l:=1) (h:=1)
    (hp.span t67_0 t67_0pay t67_0_all t67_0_cash)) he
end Cc

end Impact.Sheets
