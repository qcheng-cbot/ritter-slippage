import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ca.Ray48V0
import Impact.Sheets.Cb.Ray49V0
import Impact.Sheets.Cb.Ray50V0
import Impact.Sheets.Cb.Ray51V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ca
theorem t48_0_cash : t48_0.afford sites t48_0pay = true := by decide +kernel
theorem hit48 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile48.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center48 (l:=1) (h:=1)
    (hp.span t48_0 t48_0pay t48_0_all t48_0_cash)) he
end Ca
namespace Cb
theorem t49_0_cash : t49_0.afford sites t49_0pay = true := by decide +kernel
theorem hit49 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile49.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center49 (l:=1) (h:=1)
    (hp.span t49_0 t49_0pay t49_0_all t49_0_cash)) he
end Cb
namespace Cb
theorem t50_0_cash : t50_0.afford sites t50_0pay = true := by decide +kernel
theorem hit50 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile50.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center50 (l:=1) (h:=1)
    (hp.span t50_0 t50_0pay t50_0_all t50_0_cash)) he
end Cb
namespace Cb
theorem t51_0_cash : t51_0.afford sites t51_0pay = true := by decide +kernel
theorem hit51 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile51.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center51 (l:=1) (h:=1)
    (hp.span t51_0 t51_0pay t51_0_all t51_0_cash)) he
end Cb

end Impact.Sheets
