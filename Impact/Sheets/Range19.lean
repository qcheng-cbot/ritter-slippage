import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cd.Ray76V0
import Impact.Sheets.Cd.Ray77V0
import Impact.Sheets.Ce.Ray78V0
import Impact.Sheets.Ce.Ray79V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cd
theorem t76_0_cash : t76_0.afford sites t76_0pay = true := by decide +kernel
theorem hit76 {x y : ℝ} (h : Bad sites (framed.X x y) (framed.Y x y)) :
    tile76.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center76 (l:=1) (h:=1)
    (hp.span t76_0 t76_0pay t76_0_all t76_0_cash)) he
end Cd
namespace Cd
theorem t77_0_cash : t77_0.afford sites t77_0pay = true := by decide +kernel
theorem hit77 {x y : ℝ} (h : Bad sites (framed.X x y) (framed.Y x y)) :
    tile77.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center77 (l:=1) (h:=1)
    (hp.span t77_0 t77_0pay t77_0_all t77_0_cash)) he
end Cd
namespace Ce
theorem t78_0_cash : t78_0.afford sites t78_0pay = true := by decide +kernel
theorem hit78 {x y : ℝ} (h : Bad sites (framee.X x y) (framee.Y x y)) :
    tile78.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center78 (l:=1) (h:=1)
    (hp.span t78_0 t78_0pay t78_0_all t78_0_cash)) he
end Ce
namespace Ce
theorem t79_0_cash : t79_0.afford sites t79_0pay = true := by decide +kernel
theorem hit79 {x y : ℝ} (h : Bad sites (framee.X x y) (framee.Y x y)) :
    tile79.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center79 (l:=1) (h:=1)
    (hp.span t79_0 t79_0pay t79_0_all t79_0_cash)) he
end Ce

end Impact.Sheets
