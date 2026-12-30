import Impact.Sheets.C0.Sites
import Impact.Sheets.TilePlan
import Impact.Cone.Linear
import Impact.Sheets.Cf.Views
import Impact.Sheets.C0.BetaCheck
import Impact.Sheets.Cf.Matrix
namespace Impact.Sheets.Cf
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

open Gap.Panels
theorem applies : framef.agree C0.sites sites = true := by decide +kernel
theorem certificate : Certified nodes sites := ⟨rows,axes,pos,windows,C0.valid⟩
theorem locate {x y : ℝ} (h : AllBad nodes C0.sites x y) :
    Bad sites (framef.X x y) (framef.Y x y) := h _ _ certificate applies

end Impact.Sheets.Cf
