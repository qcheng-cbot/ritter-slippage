import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ck.Ray108V0
import Impact.Sheets.Ck.Ray109V0
import Impact.Sheets.Cl.Ray110V0
import Impact.Sheets.Cl.Ray111V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ck
theorem t108_0_cash : t108_0.afford sites t108_0pay = true := by decide +kernel
theorem hit108 {x y : ℝ} (h : Bad sites (framek.X x y) (framek.Y x y)) :
    tile108.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center108 (l:=1) (h:=1)
    (hp.span t108_0 t108_0pay t108_0_all t108_0_cash)) he
end Ck
namespace Ck
theorem t109_0_cash : t109_0.afford sites t109_0pay = true := by decide +kernel
theorem hit109 {x y : ℝ} (h : Bad sites (framek.X x y) (framek.Y x y)) :
    tile109.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center109 (l:=1) (h:=1)
    (hp.span t109_0 t109_0pay t109_0_all t109_0_cash)) he
end Ck
namespace Cl
theorem t110_0_cash : t110_0.afford sites t110_0pay = true := by decide +kernel
theorem hit110 {x y : ℝ} (h : Bad sites (framel.X x y) (framel.Y x y)) :
    tile110.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center110 (l:=1) (h:=1)
    (hp.span t110_0 t110_0pay t110_0_all t110_0_cash)) he
end Cl
namespace Cl
theorem t111_0_cash : t111_0.afford sites t111_0pay = true := by decide +kernel
theorem hit111 {x y : ℝ} (h : Bad sites (framel.X x y) (framel.Y x y)) :
    tile111.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center111 (l:=1) (h:=1)
    (hp.span t111_0 t111_0pay t111_0_all t111_0_cash)) he
end Cl

end Impact.Sheets
