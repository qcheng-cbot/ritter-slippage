import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ca.Ray44V0
import Impact.Sheets.Ca.Ray45V0
import Impact.Sheets.Ca.Ray46V0
import Impact.Sheets.Ca.Ray47V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ca
theorem t44_0_cash : t44_0.afford sites t44_0pay = true := by decide +kernel
theorem hit44 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile44.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center44 (l:=1) (h:=1)
    (hp.span t44_0 t44_0pay t44_0_all t44_0_cash)) he
end Ca
namespace Ca
theorem t45_0_cash : t45_0.afford sites t45_0pay = true := by decide +kernel
theorem hit45 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile45.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center45 (l:=1) (h:=1)
    (hp.span t45_0 t45_0pay t45_0_all t45_0_cash)) he
end Ca
namespace Ca
theorem t46_0_cash : t46_0.afford sites t46_0pay = true := by decide +kernel
theorem hit46 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile46.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center46 (l:=1) (h:=1)
    (hp.span t46_0 t46_0pay t46_0_all t46_0_cash)) he
end Ca
namespace Ca
theorem t47_0_cash : t47_0.afford sites t47_0pay = true := by decide +kernel
theorem hit47 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile47.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center47 (l:=1) (h:=1)
    (hp.span t47_0 t47_0pay t47_0_all t47_0_cash)) he
end Ca

end Impact.Sheets
