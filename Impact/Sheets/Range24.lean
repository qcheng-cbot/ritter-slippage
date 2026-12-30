import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ci.Ray96V0
import Impact.Sheets.Ci.Ray97V0
import Impact.Sheets.Cj.Ray98V0
import Impact.Sheets.Cj.Ray99V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ci
theorem t96_0_cash : t96_0.afford sites t96_0pay = true := by decide +kernel
theorem hit96 {x y : ℝ} (h : Bad sites (framei.X x y) (framei.Y x y)) :
    tile96.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center96 (l:=1) (h:=1)
    (hp.span t96_0 t96_0pay t96_0_all t96_0_cash)) he
end Ci
namespace Ci
theorem t97_0_cash : t97_0.afford sites t97_0pay = true := by decide +kernel
theorem hit97 {x y : ℝ} (h : Bad sites (framei.X x y) (framei.Y x y)) :
    tile97.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center97 (l:=1) (h:=1)
    (hp.span t97_0 t97_0pay t97_0_all t97_0_cash)) he
end Ci
namespace Cj
theorem t98_0_cash : t98_0.afford sites t98_0pay = true := by decide +kernel
theorem hit98 {x y : ℝ} (h : Bad sites (framej.X x y) (framej.Y x y)) :
    tile98.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center98 (l:=1) (h:=1)
    (hp.span t98_0 t98_0pay t98_0_all t98_0_cash)) he
end Cj
namespace Cj
theorem t99_0_cash : t99_0.afford sites t99_0pay = true := by decide +kernel
theorem hit99 {x y : ℝ} (h : Bad sites (framej.X x y) (framej.Y x y)) :
    tile99.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center99 (l:=1) (h:=1)
    (hp.span t99_0 t99_0pay t99_0_all t99_0_cash)) he
end Cj

end Impact.Sheets
