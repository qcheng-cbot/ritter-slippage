import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cc.Ray68V0
import Impact.Sheets.Cc.Ray69V0
import Impact.Sheets.Cc.Ray70V0
import Impact.Sheets.Cc.Ray71V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cc
theorem t68_0_cash : t68_0.afford sites t68_0pay = true := by decide +kernel
theorem hit68 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile68.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center68 (l:=1) (h:=1)
    (hp.span t68_0 t68_0pay t68_0_all t68_0_cash)) he
end Cc
namespace Cc
theorem t69_0_cash : t69_0.afford sites t69_0pay = true := by decide +kernel
theorem hit69 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile69.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center69 (l:=1) (h:=1)
    (hp.span t69_0 t69_0pay t69_0_all t69_0_cash)) he
end Cc
namespace Cc
theorem t70_0_cash : t70_0.afford sites t70_0pay = true := by decide +kernel
theorem hit70 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile70.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center70 (l:=1) (h:=1)
    (hp.span t70_0 t70_0pay t70_0_all t70_0_cash)) he
end Cc
namespace Cc
theorem t71_0_cash : t71_0.afford sites t71_0pay = true := by decide +kernel
theorem hit71 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile71.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center71 (l:=1) (h:=1)
    (hp.span t71_0 t71_0pay t71_0_all t71_0_cash)) he
end Cc

end Impact.Sheets
