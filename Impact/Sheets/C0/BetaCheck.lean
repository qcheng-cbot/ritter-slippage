import Impact.Sheets.C0.Axes
import Impact.Rank.Adjoints
namespace Impact.Sheets.C0
open Rank
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem valid : ∀ q ∈ axes, ValidBasis q := by
  simp only [axes,List.forall_mem_cons]
  norm_num [ValidBasis,matched,average,beta]

end Impact.Sheets.C0
