import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Co.Ray132V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Co
theorem t132_0_cash : t132_0.afford sites t132_0pay = true := by decide +kernel
theorem hit132 {x y : ℝ} (h : Bad sites (frameo.X x y) (frameo.Y x y)) :
    tile132.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center132 (l:=1) (h:=1)
    (hp.span t132_0 t132_0pay t132_0_all t132_0_cash)) he
end Co

end Impact.Sheets
