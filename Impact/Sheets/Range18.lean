import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cd.Ray72V0
import Impact.Sheets.Cd.Ray73V0
import Impact.Sheets.Cd.Ray74V0
import Impact.Sheets.Cd.Ray75V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cd
theorem t72_0_cash : t72_0.afford sites t72_0pay = true := by decide +kernel
theorem hit72 {x y : ℝ} (h : Bad sites (framed.X x y) (framed.Y x y)) :
    tile72.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center72 (l:=1) (h:=1)
    (hp.span t72_0 t72_0pay t72_0_all t72_0_cash)) he
end Cd
namespace Cd
theorem t73_0_cash : t73_0.afford sites t73_0pay = true := by decide +kernel
theorem hit73 {x y : ℝ} (h : Bad sites (framed.X x y) (framed.Y x y)) :
    tile73.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center73 (l:=1) (h:=1)
    (hp.span t73_0 t73_0pay t73_0_all t73_0_cash)) he
end Cd
namespace Cd
theorem t74_0_cash : t74_0.afford sites t74_0pay = true := by decide +kernel
theorem hit74 {x y : ℝ} (h : Bad sites (framed.X x y) (framed.Y x y)) :
    tile74.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center74 (l:=1) (h:=1)
    (hp.span t74_0 t74_0pay t74_0_all t74_0_cash)) he
end Cd
namespace Cd
theorem t75_0_cash : t75_0.afford sites t75_0pay = true := by decide +kernel
theorem hit75 {x y : ℝ} (h : Bad sites (framed.X x y) (framed.Y x y)) :
    tile75.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center75 (l:=1) (h:=1)
    (hp.span t75_0 t75_0pay t75_0_all t75_0_cash)) he
end Cd

end Impact.Sheets
