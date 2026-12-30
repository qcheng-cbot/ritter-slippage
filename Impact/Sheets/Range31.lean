import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Co.Ray124V0
import Impact.Sheets.Co.Ray125V0
import Impact.Sheets.Co.Ray126V0
import Impact.Sheets.Co.Ray127V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Co
theorem t124_0_cash : t124_0.afford sites t124_0pay = true := by decide +kernel
theorem hit124 {x y : ℝ} (h : Bad sites (frameo.X x y) (frameo.Y x y)) :
    tile124.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center124 (l:=1) (h:=1)
    (hp.span t124_0 t124_0pay t124_0_all t124_0_cash)) he
end Co
namespace Co
theorem t125_0_cash : t125_0.afford sites t125_0pay = true := by decide +kernel
theorem hit125 {x y : ℝ} (h : Bad sites (frameo.X x y) (frameo.Y x y)) :
    tile125.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center125 (l:=1) (h:=1)
    (hp.span t125_0 t125_0pay t125_0_all t125_0_cash)) he
end Co
namespace Co
theorem t126_0_cash : t126_0.afford sites t126_0pay = true := by decide +kernel
theorem hit126 {x y : ℝ} (h : Bad sites (frameo.X x y) (frameo.Y x y)) :
    tile126.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center126 (l:=1) (h:=1)
    (hp.span t126_0 t126_0pay t126_0_all t126_0_cash)) he
end Co
namespace Co
theorem t127_0_cash : t127_0.afford sites t127_0pay = true := by decide +kernel
theorem hit127 {x y : ℝ} (h : Bad sites (frameo.X x y) (frameo.Y x y)) :
    tile127.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center127 (l:=1) (h:=1)
    (hp.span t127_0 t127_0pay t127_0_all t127_0_cash)) he
end Co

end Impact.Sheets
