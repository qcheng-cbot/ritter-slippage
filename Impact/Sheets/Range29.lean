import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cm.Ray116V0
import Impact.Sheets.Cm.Ray117V0
import Impact.Sheets.Cn.Ray118V0
import Impact.Sheets.Cn.Ray119V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cm
theorem t116_0_cash : t116_0.afford sites t116_0pay = true := by decide +kernel
theorem hit116 {x y : ℝ} (h : Bad sites (framem.X x y) (framem.Y x y)) :
    tile116.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center116 (l:=1) (h:=1)
    (hp.span t116_0 t116_0pay t116_0_all t116_0_cash)) he
end Cm
namespace Cm
theorem t117_0_cash : t117_0.afford sites t117_0pay = true := by decide +kernel
theorem hit117 {x y : ℝ} (h : Bad sites (framem.X x y) (framem.Y x y)) :
    tile117.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center117 (l:=1) (h:=1)
    (hp.span t117_0 t117_0pay t117_0_all t117_0_cash)) he
end Cm
namespace Cn
theorem t118_0_cash : t118_0.afford sites t118_0pay = true := by decide +kernel
theorem hit118 {x y : ℝ} (h : Bad sites (framen.X x y) (framen.Y x y)) :
    tile118.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center118 (l:=1) (h:=1)
    (hp.span t118_0 t118_0pay t118_0_all t118_0_cash)) he
end Cn
namespace Cn
theorem t119_0_cash : t119_0.afford sites t119_0pay = true := by decide +kernel
theorem hit119 {x y : ℝ} (h : Bad sites (framen.X x y) (framen.Y x y)) :
    tile119.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center119 (l:=1) (h:=1)
    (hp.span t119_0 t119_0pay t119_0_all t119_0_cash)) he
end Cn

end Impact.Sheets
