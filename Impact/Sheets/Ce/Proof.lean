import Impact.Sheets.C0.Sites
import Impact.Sheets.TilePlan
import Impact.Cone.Linear
import Impact.Sheets.Ce.Views
import Impact.Sheets.C0.BetaCheck
import Impact.Sheets.Ce.Matrix
namespace Impact.Sheets.Ce
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

open Gap.Panels
theorem applies : framee.agree C0.sites sites = true := by decide +kernel
theorem certificate : Certified nodes sites := ⟨rows,axes,pos,windows,C0.valid⟩
theorem locate {x y : ℝ} (h : AllBad nodes C0.sites x y) :
    Bad sites (framee.X x y) (framee.Y x y) := h _ _ certificate applies

end Impact.Sheets.Ce
