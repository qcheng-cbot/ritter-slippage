import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cf.Ray84V0
import Impact.Sheets.Cf.Ray85V0
import Impact.Sheets.Cf.Ray86V0
import Impact.Sheets.Cf.Ray87V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cf
theorem t84_0_cash : t84_0.afford sites t84_0pay = true := by decide +kernel
theorem hit84 {x y : ℝ} (h : Bad sites (framef.X x y) (framef.Y x y)) :
    tile84.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center84 (l:=1) (h:=1)
    (hp.span t84_0 t84_0pay t84_0_all t84_0_cash)) he
end Cf
namespace Cf
theorem t85_0_cash : t85_0.afford sites t85_0pay = true := by decide +kernel
theorem hit85 {x y : ℝ} (h : Bad sites (framef.X x y) (framef.Y x y)) :
    tile85.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center85 (l:=1) (h:=1)
    (hp.span t85_0 t85_0pay t85_0_all t85_0_cash)) he
end Cf
namespace Cf
theorem t86_0_cash : t86_0.afford sites t86_0pay = true := by decide +kernel
theorem hit86 {x y : ℝ} (h : Bad sites (framef.X x y) (framef.Y x y)) :
    tile86.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center86 (l:=1) (h:=1)
    (hp.span t86_0 t86_0pay t86_0_all t86_0_cash)) he
end Cf
namespace Cf
theorem t87_0_cash : t87_0.afford sites t87_0pay = true := by decide +kernel
theorem hit87 {x y : ℝ} (h : Bad sites (framef.X x y) (framef.Y x y)) :
    tile87.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center87 (l:=1) (h:=1)
    (hp.span t87_0 t87_0pay t87_0_all t87_0_cash)) he
end Cf

end Impact.Sheets
