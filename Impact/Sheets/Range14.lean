import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cb.Ray56V0
import Impact.Sheets.Cb.Ray57V0
import Impact.Sheets.Cb.Ray58V0
import Impact.Sheets.Cc.Ray59V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cb
theorem t56_0_cash : t56_0.afford sites t56_0pay = true := by decide +kernel
theorem hit56 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile56.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center56 (l:=1) (h:=1)
    (hp.span t56_0 t56_0pay t56_0_all t56_0_cash)) he
end Cb
namespace Cb
theorem t57_0_cash : t57_0.afford sites t57_0pay = true := by decide +kernel
theorem hit57 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile57.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center57 (l:=1) (h:=1)
    (hp.span t57_0 t57_0pay t57_0_all t57_0_cash)) he
end Cb
namespace Cb
theorem t58_0_cash : t58_0.afford sites t58_0pay = true := by decide +kernel
theorem hit58 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile58.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center58 (l:=1) (h:=1)
    (hp.span t58_0 t58_0pay t58_0_all t58_0_cash)) he
end Cb
namespace Cc
theorem t59_0_cash : t59_0.afford sites t59_0pay = true := by decide +kernel
theorem hit59 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile59.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center59 (l:=1) (h:=1)
    (hp.span t59_0 t59_0pay t59_0_all t59_0_cash)) he
end Cc

end Impact.Sheets
