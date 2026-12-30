import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ch.Ray92V0
import Impact.Sheets.Ch.Ray93V0
import Impact.Sheets.Ch.Ray94V0
import Impact.Sheets.Ci.Ray95V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ch
theorem t92_0_cash : t92_0.afford sites t92_0pay = true := by decide +kernel
theorem hit92 {x y : ℝ} (h : Bad sites (frameh.X x y) (frameh.Y x y)) :
    tile92.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center92 (l:=1) (h:=1)
    (hp.span t92_0 t92_0pay t92_0_all t92_0_cash)) he
end Ch
namespace Ch
theorem t93_0_cash : t93_0.afford sites t93_0pay = true := by decide +kernel
theorem hit93 {x y : ℝ} (h : Bad sites (frameh.X x y) (frameh.Y x y)) :
    tile93.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center93 (l:=1) (h:=1)
    (hp.span t93_0 t93_0pay t93_0_all t93_0_cash)) he
end Ch
namespace Ch
theorem t94_0_cash : t94_0.afford sites t94_0pay = true := by decide +kernel
theorem hit94 {x y : ℝ} (h : Bad sites (frameh.X x y) (frameh.Y x y)) :
    tile94.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center94 (l:=1) (h:=1)
    (hp.span t94_0 t94_0pay t94_0_all t94_0_cash)) he
end Ch
namespace Ci
theorem t95_0_cash : t95_0.afford sites t95_0pay = true := by decide +kernel
theorem hit95 {x y : ℝ} (h : Bad sites (framei.X x y) (framei.Y x y)) :
    tile95.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center95 (l:=1) (h:=1)
    (hp.span t95_0 t95_0pay t95_0_all t95_0_cash)) he
end Ci

end Impact.Sheets
