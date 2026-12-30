import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.C0.Ray24V0
import Impact.Sheets.C0.Ray25V0
import Impact.Sheets.Ca.Ray26V0
import Impact.Sheets.Ca.Ray27V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace C0
theorem t24_0_cash : t24_0.afford sites t24_0pay = true := by decide +kernel
theorem hit24 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile24.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center24 (l:=1) (h:=1)
    (hp.span t24_0 t24_0pay t24_0_all t24_0_cash)) he
end C0
namespace C0
theorem t25_0_cash : t25_0.afford sites t25_0pay = true := by decide +kernel
theorem hit25 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile25.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center25 (l:=1) (h:=1)
    (hp.span t25_0 t25_0pay t25_0_all t25_0_cash)) he
end C0
namespace Ca
theorem t26_0_cash : t26_0.afford sites t26_0pay = true := by decide +kernel
theorem hit26 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile26.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center26 (l:=1) (h:=1)
    (hp.span t26_0 t26_0pay t26_0_all t26_0_cash)) he
end Ca
namespace Ca
theorem t27_0_cash : t27_0.afford sites t27_0pay = true := by decide +kernel
theorem hit27 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile27.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center27 (l:=1) (h:=1)
    (hp.span t27_0 t27_0pay t27_0_all t27_0_cash)) he
end Ca

end Impact.Sheets
