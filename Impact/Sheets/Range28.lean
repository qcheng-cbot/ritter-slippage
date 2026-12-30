import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cl.Ray112V0
import Impact.Sheets.Cl.Ray113V0
import Impact.Sheets.Cl.Ray114V0
import Impact.Sheets.Cm.Ray115V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cl
theorem t112_0_cash : t112_0.afford sites t112_0pay = true := by decide +kernel
theorem hit112 {x y : ℝ} (h : Bad sites (framel.X x y) (framel.Y x y)) :
    tile112.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center112 (l:=1) (h:=1)
    (hp.span t112_0 t112_0pay t112_0_all t112_0_cash)) he
end Cl
namespace Cl
theorem t113_0_cash : t113_0.afford sites t113_0pay = true := by decide +kernel
theorem hit113 {x y : ℝ} (h : Bad sites (framel.X x y) (framel.Y x y)) :
    tile113.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center113 (l:=1) (h:=1)
    (hp.span t113_0 t113_0pay t113_0_all t113_0_cash)) he
end Cl
namespace Cl
theorem t114_0_cash : t114_0.afford sites t114_0pay = true := by decide +kernel
theorem hit114 {x y : ℝ} (h : Bad sites (framel.X x y) (framel.Y x y)) :
    tile114.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center114 (l:=1) (h:=1)
    (hp.span t114_0 t114_0pay t114_0_all t114_0_cash)) he
end Cl
namespace Cm
theorem t115_0_cash : t115_0.afford sites t115_0pay = true := by decide +kernel
theorem hit115 {x y : ℝ} (h : Bad sites (framem.X x y) (framem.Y x y)) :
    tile115.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center115 (l:=1) (h:=1)
    (hp.span t115_0 t115_0pay t115_0_all t115_0_cash)) he
end Cm

end Impact.Sheets
