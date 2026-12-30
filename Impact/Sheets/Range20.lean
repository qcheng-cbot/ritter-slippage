import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ce.Ray80V0
import Impact.Sheets.Ce.Ray81V0
import Impact.Sheets.Ce.Ray82V0
import Impact.Sheets.Ce.Ray83V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ce
theorem t80_0_cash : t80_0.afford sites t80_0pay = true := by decide +kernel
theorem hit80 {x y : ℝ} (h : Bad sites (framee.X x y) (framee.Y x y)) :
    tile80.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center80 (l:=1) (h:=1)
    (hp.span t80_0 t80_0pay t80_0_all t80_0_cash)) he
end Ce
namespace Ce
theorem t81_0_cash : t81_0.afford sites t81_0pay = true := by decide +kernel
theorem hit81 {x y : ℝ} (h : Bad sites (framee.X x y) (framee.Y x y)) :
    tile81.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center81 (l:=1) (h:=1)
    (hp.span t81_0 t81_0pay t81_0_all t81_0_cash)) he
end Ce
namespace Ce
theorem t82_0_cash : t82_0.afford sites t82_0pay = true := by decide +kernel
theorem hit82 {x y : ℝ} (h : Bad sites (framee.X x y) (framee.Y x y)) :
    tile82.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center82 (l:=1) (h:=1)
    (hp.span t82_0 t82_0pay t82_0_all t82_0_cash)) he
end Ce
namespace Ce
theorem t83_0_cash : t83_0.afford sites t83_0pay = true := by decide +kernel
theorem hit83 {x y : ℝ} (h : Bad sites (framee.X x y) (framee.Y x y)) :
    tile83.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center83 (l:=1) (h:=1)
    (hp.span t83_0 t83_0pay t83_0_all t83_0_cash)) he
end Ce

end Impact.Sheets
