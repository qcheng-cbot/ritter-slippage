import Impact.Sheets.C0.Sites
import Impact.Sheets.TilePlan
import Impact.Cone.Linear
import Impact.Sheets.Ci.Views
import Impact.Sheets.C0.BetaCheck
import Impact.Sheets.Ci.Matrix
namespace Impact.Sheets.Ci
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

open Gap.Panels
theorem applies : framei.agree C0.sites sites = true := by decide +kernel
theorem certificate : Certified nodes sites := ⟨rows,axes,pos,windows,C0.valid⟩
theorem locate {x y : ℝ} (h : AllBad nodes C0.sites x y) :
    Bad sites (framei.X x y) (framei.Y x y) := h _ _ certificate applies

end Impact.Sheets.Ci
