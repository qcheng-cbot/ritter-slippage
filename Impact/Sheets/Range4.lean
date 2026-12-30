import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.C0.Ray16V0
import Impact.Sheets.C0.Ray17V0
import Impact.Sheets.C0.Ray18V0
import Impact.Sheets.C0.Ray19V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace C0
theorem t16_0_cash : t16_0.afford sites t16_0pay = true := by decide +kernel
theorem hit16 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile16.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center16 (l:=1) (h:=1)
    (hp.span t16_0 t16_0pay t16_0_all t16_0_cash)) he
end C0
namespace C0
theorem t17_0_cash : t17_0.afford sites t17_0pay = true := by decide +kernel
theorem hit17 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile17.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center17 (l:=1) (h:=1)
    (hp.span t17_0 t17_0pay t17_0_all t17_0_cash)) he
end C0
namespace C0
theorem t18_0_cash : t18_0.afford sites t18_0pay = true := by decide +kernel
theorem hit18 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile18.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center18 (l:=1) (h:=1)
    (hp.span t18_0 t18_0pay t18_0_all t18_0_cash)) he
end C0
namespace C0
theorem t19_0_cash : t19_0.afford sites t19_0pay = true := by decide +kernel
theorem hit19 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile19.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center19 (l:=1) (h:=1)
    (hp.span t19_0 t19_0pay t19_0_all t19_0_cash)) he
end C0

end Impact.Sheets
