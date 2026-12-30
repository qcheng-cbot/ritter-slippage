import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ck.Ray104V0
import Impact.Sheets.Ck.Ray105V0
import Impact.Sheets.Ck.Ray106V0
import Impact.Sheets.Ck.Ray107V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ck
theorem t104_0_cash : t104_0.afford sites t104_0pay = true := by decide +kernel
theorem hit104 {x y : ℝ} (h : Bad sites (framek.X x y) (framek.Y x y)) :
    tile104.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center104 (l:=1) (h:=1)
    (hp.span t104_0 t104_0pay t104_0_all t104_0_cash)) he
end Ck
namespace Ck
theorem t105_0_cash : t105_0.afford sites t105_0pay = true := by decide +kernel
theorem hit105 {x y : ℝ} (h : Bad sites (framek.X x y) (framek.Y x y)) :
    tile105.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center105 (l:=1) (h:=1)
    (hp.span t105_0 t105_0pay t105_0_all t105_0_cash)) he
end Ck
namespace Ck
theorem t106_0_cash : t106_0.afford sites t106_0pay = true := by decide +kernel
theorem hit106 {x y : ℝ} (h : Bad sites (framek.X x y) (framek.Y x y)) :
    tile106.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center106 (l:=1) (h:=1)
    (hp.span t106_0 t106_0pay t106_0_all t106_0_cash)) he
end Ck
namespace Ck
theorem t107_0_cash : t107_0.afford sites t107_0pay = true := by decide +kernel
theorem hit107 {x y : ℝ} (h : Bad sites (framek.X x y) (framek.Y x y)) :
    tile107.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center107 (l:=1) (h:=1)
    (hp.span t107_0 t107_0pay t107_0_all t107_0_cash)) he
end Ck

end Impact.Sheets
