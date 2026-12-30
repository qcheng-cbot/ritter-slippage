import Impact.Gap.Witness
import Impact.Rank.Global
import Impact.Sheets.Control

/-! The related projections and their common safe fee. -/
namespace Impact.Sheets
open Gap.Panels

theorem tables {ι : Type} [Fintype ι] (g : Grid ι) (m : ι → Mix)
    (hm : g.Balanced m) : 0 ≤ g.J m + 2484/100000*g.D m :=
  Rank.safe ⟨chain_ok,all_ready⟩ C0.pos impossible g m hm

theorem upper : threshold ≤ 2484/100000 :=
  Rank.by_mesh (2484/100000) (by norm_num) fun _ _ => tables _ _

theorem strict : threshold < 1/40 := upper.trans_lt (by norm_num)

end Impact.Sheets
