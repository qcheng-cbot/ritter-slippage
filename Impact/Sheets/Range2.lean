import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.C0.Ray8V0
import Impact.Sheets.C0.Ray9V0
import Impact.Sheets.C0.Ray10V0
import Impact.Sheets.C0.Ray11V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace C0
theorem t8_0_cash : t8_0.afford sites t8_0pay = true := by decide +kernel
theorem hit8 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile8.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center8 (l:=1) (h:=1)
    (hp.span t8_0 t8_0pay t8_0_all t8_0_cash)) he
end C0
namespace C0
theorem t9_0_cash : t9_0.afford sites t9_0pay = true := by decide +kernel
theorem hit9 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile9.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center9 (l:=1) (h:=1)
    (hp.span t9_0 t9_0pay t9_0_all t9_0_cash)) he
end C0
namespace C0
theorem t10_0_cash : t10_0.afford sites t10_0pay = true := by decide +kernel
theorem hit10 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile10.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center10 (l:=1) (h:=1)
    (hp.span t10_0 t10_0pay t10_0_all t10_0_cash)) he
end C0
namespace C0
theorem t11_0_cash : t11_0.afford sites t11_0pay = true := by decide +kernel
theorem hit11 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile11.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center11 (l:=1) (h:=1)
    (hp.span t11_0 t11_0pay t11_0_all t11_0_cash)) he
end C0

end Impact.Sheets
