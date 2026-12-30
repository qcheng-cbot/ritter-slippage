import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ca.Ray40V0
import Impact.Sheets.Ca.Ray41V0
import Impact.Sheets.Ca.Ray42V0
import Impact.Sheets.Ca.Ray43V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ca
theorem t40_0_cash : t40_0.afford sites t40_0pay = true := by decide +kernel
theorem hit40 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile40.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center40 (l:=1) (h:=1)
    (hp.span t40_0 t40_0pay t40_0_all t40_0_cash)) he
end Ca
namespace Ca
theorem t41_0_cash : t41_0.afford sites t41_0pay = true := by decide +kernel
theorem hit41 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile41.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center41 (l:=1) (h:=1)
    (hp.span t41_0 t41_0pay t41_0_all t41_0_cash)) he
end Ca
namespace Ca
theorem t42_0_cash : t42_0.afford sites t42_0pay = true := by decide +kernel
theorem hit42 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile42.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center42 (l:=1) (h:=1)
    (hp.span t42_0 t42_0pay t42_0_all t42_0_cash)) he
end Ca
namespace Ca
theorem t43_0_cash : t43_0.afford sites t43_0pay = true := by decide +kernel
theorem hit43 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile43.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center43 (l:=1) (h:=1)
    (hp.span t43_0 t43_0pay t43_0_all t43_0_cash)) he
end Ca

end Impact.Sheets
