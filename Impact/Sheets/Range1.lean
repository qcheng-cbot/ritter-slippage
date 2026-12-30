import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.C0.Ray4V0
import Impact.Sheets.C0.Ray5V0
import Impact.Sheets.C0.Ray6V0
import Impact.Sheets.C0.Ray7V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace C0
theorem t4_0_cash : t4_0.afford sites t4_0pay = true := by decide +kernel
theorem hit4 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile4.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center4 (l:=1) (h:=1)
    (hp.span t4_0 t4_0pay t4_0_all t4_0_cash)) he
end C0
namespace C0
theorem t5_0_cash : t5_0.afford sites t5_0pay = true := by decide +kernel
theorem hit5 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile5.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center5 (l:=1) (h:=1)
    (hp.span t5_0 t5_0pay t5_0_all t5_0_cash)) he
end C0
namespace C0
theorem t6_0_cash : t6_0.afford sites t6_0pay = true := by decide +kernel
theorem hit6 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile6.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center6 (l:=1) (h:=1)
    (hp.span t6_0 t6_0pay t6_0_all t6_0_cash)) he
end C0
namespace C0
theorem t7_0_cash : t7_0.afford sites t7_0pay = true := by decide +kernel
theorem hit7 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile7.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center7 (l:=1) (h:=1)
    (hp.span t7_0 t7_0pay t7_0_all t7_0_cash)) he
end C0

end Impact.Sheets
