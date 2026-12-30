import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cn.Ray120V0
import Impact.Sheets.Cn.Ray121V0
import Impact.Sheets.Cn.Ray122V0
import Impact.Sheets.Cn.Ray123V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cn
theorem t120_0_cash : t120_0.afford sites t120_0pay = true := by decide +kernel
theorem hit120 {x y : ℝ} (h : Bad sites (framen.X x y) (framen.Y x y)) :
    tile120.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center120 (l:=1) (h:=1)
    (hp.span t120_0 t120_0pay t120_0_all t120_0_cash)) he
end Cn
namespace Cn
theorem t121_0_cash : t121_0.afford sites t121_0pay = true := by decide +kernel
theorem hit121 {x y : ℝ} (h : Bad sites (framen.X x y) (framen.Y x y)) :
    tile121.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center121 (l:=1) (h:=1)
    (hp.span t121_0 t121_0pay t121_0_all t121_0_cash)) he
end Cn
namespace Cn
theorem t122_0_cash : t122_0.afford sites t122_0pay = true := by decide +kernel
theorem hit122 {x y : ℝ} (h : Bad sites (framen.X x y) (framen.Y x y)) :
    tile122.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center122 (l:=1) (h:=1)
    (hp.span t122_0 t122_0pay t122_0_all t122_0_cash)) he
end Cn
namespace Cn
theorem t123_0_cash : t123_0.afford sites t123_0pay = true := by decide +kernel
theorem hit123 {x y : ℝ} (h : Bad sites (framen.X x y) (framen.Y x y)) :
    tile123.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center123 (l:=1) (h:=1)
    (hp.span t123_0 t123_0pay t123_0_all t123_0_cash)) he
end Cn

end Impact.Sheets
