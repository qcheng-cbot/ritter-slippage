import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.C0.Ray20V0
import Impact.Sheets.C0.Ray21V0
import Impact.Sheets.C0.Ray22V0
import Impact.Sheets.C0.Ray23V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace C0
theorem t20_0_cash : t20_0.afford sites t20_0pay = true := by decide +kernel
theorem hit20 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile20.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center20 (l:=1) (h:=1)
    (hp.span t20_0 t20_0pay t20_0_all t20_0_cash)) he
end C0
namespace C0
theorem t21_0_cash : t21_0.afford sites t21_0pay = true := by decide +kernel
theorem hit21 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile21.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center21 (l:=1) (h:=1)
    (hp.span t21_0 t21_0pay t21_0_all t21_0_cash)) he
end C0
namespace C0
theorem t22_0_cash : t22_0.afford sites t22_0pay = true := by decide +kernel
theorem hit22 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile22.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center22 (l:=1) (h:=1)
    (hp.span t22_0 t22_0pay t22_0_all t22_0_cash)) he
end C0
namespace C0
theorem t23_0_cash : t23_0.afford sites t23_0pay = true := by decide +kernel
theorem hit23 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile23.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center23 (l:=1) (h:=1)
    (hp.span t23_0 t23_0pay t23_0_all t23_0_cash)) he
end C0

end Impact.Sheets
