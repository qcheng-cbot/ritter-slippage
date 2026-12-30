import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cj.Ray100V0
import Impact.Sheets.Cj.Ray101V0
import Impact.Sheets.Cj.Ray102V0
import Impact.Sheets.Cj.Ray103V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cj
theorem t100_0_cash : t100_0.afford sites t100_0pay = true := by decide +kernel
theorem hit100 {x y : ℝ} (h : Bad sites (framej.X x y) (framej.Y x y)) :
    tile100.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center100 (l:=1) (h:=1)
    (hp.span t100_0 t100_0pay t100_0_all t100_0_cash)) he
end Cj
namespace Cj
theorem t101_0_cash : t101_0.afford sites t101_0pay = true := by decide +kernel
theorem hit101 {x y : ℝ} (h : Bad sites (framej.X x y) (framej.Y x y)) :
    tile101.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center101 (l:=1) (h:=1)
    (hp.span t101_0 t101_0pay t101_0_all t101_0_cash)) he
end Cj
namespace Cj
theorem t102_0_cash : t102_0.afford sites t102_0pay = true := by decide +kernel
theorem hit102 {x y : ℝ} (h : Bad sites (framej.X x y) (framej.Y x y)) :
    tile102.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center102 (l:=1) (h:=1)
    (hp.span t102_0 t102_0pay t102_0_all t102_0_cash)) he
end Cj
namespace Cj
theorem t103_0_cash : t103_0.afford sites t103_0pay = true := by decide +kernel
theorem hit103 {x y : ℝ} (h : Bad sites (framej.X x y) (framej.Y x y)) :
    tile103.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center103 (l:=1) (h:=1)
    (hp.span t103_0 t103_0pay t103_0_all t103_0_cash)) he
end Cj

end Impact.Sheets
