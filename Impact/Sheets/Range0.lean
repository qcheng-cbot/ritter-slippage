import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.TilePlan
import Impact.Sheets.C0.Ray0V0
import Impact.Sheets.C0.Ray1V0
import Impact.Sheets.C0.Ray2V0
import Impact.Sheets.C0.Ray3V0
namespace Impact.Sheets
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace C0
theorem t0_0_cash : t0_0.afford sites t0_0pay = true := by decide +kernel
theorem hit0 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile0.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center0 (l:=1) (h:=1)
    (hp.span t0_0 t0_0pay t0_0_all t0_0_cash)) he
end C0
namespace C0
theorem t1_0_cash : t1_0.afford sites t1_0pay = true := by decide +kernel
theorem hit1 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile1.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center1 (l:=1) (h:=1)
    (hp.span t1_0 t1_0pay t1_0_all t1_0_cash)) he
end C0
namespace C0
theorem t2_0_cash : t2_0.afford sites t2_0pay = true := by decide +kernel
theorem hit2 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile2.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center2 (l:=1) (h:=1)
    (hp.span t2_0 t2_0pay t2_0_all t2_0_cash)) he
end C0
namespace C0
theorem t3_0_cash : t3_0.afford sites t3_0pay = true := by decide +kernel
theorem hit3 {x y : ℝ} (h : Bad sites (frame0.X x y) (frame0.Y x y)) :
    tile3.missed (scale*x) (scale*y) := by
  obtain ⟨e,hp,he⟩ := h
  exact missed_of_paid (Plane.fromSpan center3 (l:=1) (h:=1)
    (hp.span t3_0 t3_0pay t3_0_all t3_0_cash)) he
end C0

end Impact.Sheets
