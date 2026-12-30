import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.C0.Ray12V0
import Impact.Sheets.C0.Ray13V0
import Impact.Sheets.C0.Ray14V0
import Impact.Sheets.C0.Ray15V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace C0
theorem t12_0_cash : t12_0.afford sites t12_0pay = true := by decide +kernel
theorem hit12 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile12.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center12 (l:=1) (h:=1)
    (hp.span t12_0 t12_0pay t12_0_all t12_0_cash)) he
end C0
namespace C0
theorem t13_0_cash : t13_0.afford sites t13_0pay = true := by decide +kernel
theorem hit13 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile13.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center13 (l:=1) (h:=1)
    (hp.span t13_0 t13_0pay t13_0_all t13_0_cash)) he
end C0
namespace C0
theorem t14_0_cash : t14_0.afford sites t14_0pay = true := by decide +kernel
theorem hit14 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile14.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center14 (l:=1) (h:=1)
    (hp.span t14_0 t14_0pay t14_0_all t14_0_cash)) he
end C0
namespace C0
theorem t15_0_cash : t15_0.afford sites t15_0pay = true := by decide +kernel
theorem hit15 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile15.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center15 (l:=1) (h:=1)
    (hp.span t15_0 t15_0pay t15_0_all t15_0_cash)) he
end C0

end Impact.Sheets
