import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.Cb.Ray52V0
import Impact.Sheets.Cb.Ray53V0
import Impact.Sheets.Cb.Ray54V0
import Impact.Sheets.Cb.Ray55V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Cb
theorem t52_0_cash : t52_0.afford sites t52_0pay = true := by decide +kernel
theorem hit52 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile52.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center52 (l:=1) (h:=1)
    (hp.span t52_0 t52_0pay t52_0_all t52_0_cash)) he
end Cb
namespace Cb
theorem t53_0_cash : t53_0.afford sites t53_0pay = true := by decide +kernel
theorem hit53 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile53.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center53 (l:=1) (h:=1)
    (hp.span t53_0 t53_0pay t53_0_all t53_0_cash)) he
end Cb
namespace Cb
theorem t54_0_cash : t54_0.afford sites t54_0pay = true := by decide +kernel
theorem hit54 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile54.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center54 (l:=1) (h:=1)
    (hp.span t54_0 t54_0pay t54_0_all t54_0_cash)) he
end Cb
namespace Cb
theorem t55_0_cash : t55_0.afford sites t55_0pay = true := by decide +kernel
theorem hit55 {x y : ℝ} (h : Bad sites (frameb.X x y) (frameb.Y x y)) :
    tile55.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center55 (l:=1) (h:=1)
    (hp.span t55_0 t55_0pay t55_0_all t55_0_cash)) he
end Cb

end Impact.Sheets
