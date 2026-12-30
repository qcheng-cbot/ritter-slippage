import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cc.Ray60V0
import Impact.Sheets.Cc.Ray61V0
import Impact.Sheets.Cc.Ray62V0
import Impact.Sheets.Cc.Ray63V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cc
theorem t60_0_cash : t60_0.afford sites t60_0pay = true := by decide +kernel
theorem hit60 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile60.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center60 (l:=1) (h:=1)
    (hp.span t60_0 t60_0pay t60_0_all t60_0_cash)) he
end Cc
namespace Cc
theorem t61_0_cash : t61_0.afford sites t61_0pay = true := by decide +kernel
theorem hit61 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile61.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center61 (l:=1) (h:=1)
    (hp.span t61_0 t61_0pay t61_0_all t61_0_cash)) he
end Cc
namespace Cc
theorem t62_0_cash : t62_0.afford sites t62_0pay = true := by decide +kernel
theorem hit62 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile62.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center62 (l:=1) (h:=1)
    (hp.span t62_0 t62_0pay t62_0_all t62_0_cash)) he
end Cc
namespace Cc
theorem t63_0_cash : t63_0.afford sites t63_0pay = true := by decide +kernel
theorem hit63 {x y : ℝ} (h : Bad sites (framec.X x y) (framec.Y x y)) :
    tile63.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center63 (l:=1) (h:=1)
    (hp.span t63_0 t63_0pay t63_0_all t63_0_cash)) he
end Cc

end Impact.Sheets
