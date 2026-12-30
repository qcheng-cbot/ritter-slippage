import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ca.Ray36V0
import Impact.Sheets.Ca.Ray37V0
import Impact.Sheets.Ca.Ray38V0
import Impact.Sheets.Ca.Ray39V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ca
theorem t36_0_cash : t36_0.afford sites t36_0pay = true := by decide +kernel
theorem hit36 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile36.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center36 (l:=1) (h:=1)
    (hp.span t36_0 t36_0pay t36_0_all t36_0_cash)) he
end Ca
namespace Ca
theorem t37_0_cash : t37_0.afford sites t37_0pay = true := by decide +kernel
theorem hit37 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile37.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center37 (l:=1) (h:=1)
    (hp.span t37_0 t37_0pay t37_0_all t37_0_cash)) he
end Ca
namespace Ca
theorem t38_0_cash : t38_0.afford sites t38_0pay = true := by decide +kernel
theorem hit38 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile38.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center38 (l:=1) (h:=1)
    (hp.span t38_0 t38_0pay t38_0_all t38_0_cash)) he
end Ca
namespace Ca
theorem t39_0_cash : t39_0.afford sites t39_0pay = true := by decide +kernel
theorem hit39 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile39.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center39 (l:=1) (h:=1)
    (hp.span t39_0 t39_0pay t39_0_all t39_0_cash)) he
end Ca

end Impact.Sheets
