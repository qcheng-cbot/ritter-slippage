import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Ca.Ray32V0
import Impact.Sheets.Ca.Ray33V0
import Impact.Sheets.Ca.Ray34V0
import Impact.Sheets.Ca.Ray35V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Ca
theorem t32_0_cash : t32_0.afford sites t32_0pay = true := by decide +kernel
theorem hit32 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile32.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center32 (l:=1) (h:=1)
    (hp.span t32_0 t32_0pay t32_0_all t32_0_cash)) he
end Ca
namespace Ca
theorem t33_0_cash : t33_0.afford sites t33_0pay = true := by decide +kernel
theorem hit33 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile33.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center33 (l:=1) (h:=1)
    (hp.span t33_0 t33_0pay t33_0_all t33_0_cash)) he
end Ca
namespace Ca
theorem t34_0_cash : t34_0.afford sites t34_0pay = true := by decide +kernel
theorem hit34 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile34.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center34 (l:=1) (h:=1)
    (hp.span t34_0 t34_0pay t34_0_all t34_0_cash)) he
end Ca
namespace Ca
theorem t35_0_cash : t35_0.afford sites t35_0pay = true := by decide +kernel
theorem hit35 {x y : ℝ} (h : Bad sites (framea.X x y) (framea.Y x y)) :
    tile35.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center35 (l:=1) (h:=1)
    (hp.span t35_0 t35_0pay t35_0_all t35_0_cash)) he
end Ca

end Impact.Sheets
