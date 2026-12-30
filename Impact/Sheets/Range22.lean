import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cf.Ray88V0
import Impact.Sheets.Ch.Ray89V0
import Impact.Sheets.Ch.Ray90V0
import Impact.Sheets.Ch.Ray91V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cf
theorem t88_0_cash : t88_0.afford sites t88_0pay = true := by decide +kernel
theorem hit88 {x y : ℝ} (h : Bad sites (framef.X x y) (framef.Y x y)) :
    tile88.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center88 (l:=1) (h:=1)
    (hp.span t88_0 t88_0pay t88_0_all t88_0_cash)) he
end Cf
namespace Ch
theorem t89_0_cash : t89_0.afford sites t89_0pay = true := by decide +kernel
theorem hit89 {x y : ℝ} (h : Bad sites (frameh.X x y) (frameh.Y x y)) :
    tile89.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center89 (l:=1) (h:=1)
    (hp.span t89_0 t89_0pay t89_0_all t89_0_cash)) he
end Ch
namespace Ch
theorem t90_0_cash : t90_0.afford sites t90_0pay = true := by decide +kernel
theorem hit90 {x y : ℝ} (h : Bad sites (frameh.X x y) (frameh.Y x y)) :
    tile90.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center90 (l:=1) (h:=1)
    (hp.span t90_0 t90_0pay t90_0_all t90_0_cash)) he
end Ch
namespace Ch
theorem t91_0_cash : t91_0.afford sites t91_0pay = true := by decide +kernel
theorem hit91 {x y : ℝ} (h : Bad sites (frameh.X x y) (frameh.Y x y)) :
    tile91.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center91 (l:=1) (h:=1)
    (hp.span t91_0 t91_0pay t91_0_all t91_0_cash)) he
end Ch

end Impact.Sheets
