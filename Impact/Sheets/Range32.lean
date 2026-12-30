import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Co.Ray128V0
import Impact.Sheets.Co.Ray129V0
import Impact.Sheets.Co.Ray130V0
import Impact.Sheets.Co.Ray131V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Co
theorem t128_0_cash : t128_0.afford sites t128_0pay = true := by decide +kernel
theorem hit128 {x y : ℝ} (h : Bad sites (frameo.X x y) (frameo.Y x y)) :
    tile128.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center128 (l:=1) (h:=1)
    (hp.span t128_0 t128_0pay t128_0_all t128_0_cash)) he
end Co
namespace Co
theorem t129_0_cash : t129_0.afford sites t129_0pay = true := by decide +kernel
theorem hit129 {x y : ℝ} (h : Bad sites (frameo.X x y) (frameo.Y x y)) :
    tile129.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center129 (l:=1) (h:=1)
    (hp.span t129_0 t129_0pay t129_0_all t129_0_cash)) he
end Co
namespace Co
theorem t130_0_cash : t130_0.afford sites t130_0pay = true := by decide +kernel
theorem hit130 {x y : ℝ} (h : Bad sites (frameo.X x y) (frameo.Y x y)) :
    tile130.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center130 (l:=1) (h:=1)
    (hp.span t130_0 t130_0pay t130_0_all t130_0_cash)) he
end Co
namespace Co
theorem t131_0_cash : t131_0.afford sites t131_0pay = true := by decide +kernel
theorem hit131 {x y : ℝ} (h : Bad sites (frameo.X x y) (frameo.Y x y)) :
    tile131.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center131 (l:=1) (h:=1)
    (hp.span t131_0 t131_0pay t131_0_all t131_0_cash)) he
end Co

end Impact.Sheets
