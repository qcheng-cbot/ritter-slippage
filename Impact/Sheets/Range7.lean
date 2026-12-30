import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ca.Ray28V0
import Impact.Sheets.Ca.Ray29V0
import Impact.Sheets.Ca.Ray30V0
import Impact.Sheets.Ca.Ray31V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ca
theorem t28_0_cash : t28_0.afford sites t28_0pay = true := by decide +kernel
theorem hit28 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile28.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center28 (l:=1) (h:=1)
    (hp.span t28_0 t28_0pay t28_0_all t28_0_cash)) he
end Ca
namespace Ca
theorem t29_0_cash : t29_0.afford sites t29_0pay = true := by decide +kernel
theorem hit29 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile29.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center29 (l:=1) (h:=1)
    (hp.span t29_0 t29_0pay t29_0_all t29_0_cash)) he
end Ca
namespace Ca
theorem t30_0_cash : t30_0.afford sites t30_0pay = true := by decide +kernel
theorem hit30 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile30.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center30 (l:=1) (h:=1)
    (hp.span t30_0 t30_0pay t30_0_all t30_0_cash)) he
end Ca
namespace Ca
theorem t31_0_cash : t31_0.afford sites t31_0pay = true := by decide +kernel
theorem hit31 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile31.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center31 (l:=1) (h:=1)
    (hp.span t31_0 t31_0pay t31_0_all t31_0_cash)) he
end Ca

end Impact.Sheets
