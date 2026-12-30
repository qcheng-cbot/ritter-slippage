import Impact.Fine.Result
import Impact.Explicit
/-! Extra digits in the lower witness and a continuous realization. -/
noncomputable section
namespace Impact.Fine
open Cert
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem extended :
    (grid sc cells ordered).J (profile sc cells) +
      (2459460426199:ℝ)/100000000000000 * (grid sc cells ordered).D (profile sc cells) < 0 := by
  have h : total sc cells 2459460426199 100000000000000 = true := by decide +kernel
  exact (valid sc cells ordered _ _ h allGood).2

theorem sharp : (2459460426199:ℝ)/100000000000000 < threshold :=
  Tiles.lower (grid sc cells ordered) (profile sc cells) witness.1 extended

theorem expense_lower :
    2/5 ≤ (grid sc cells ordered).D (profile sc cells) := by
  have h : 2 * (sc.T * sc.M * sc.R^4) ≤
      5 * (cells.map (fun i => i.total sc)).sum := by decide +kernel
  have hh : (2:ℝ) * ((sc.T:ℝ) * sc.M * sc.R^4) ≤
      5 * (↑((cells.map (fun i => i.total sc)).sum : ℕ):ℝ) := by exact_mod_cast h
  rw [← profile_cost sc cells ordered] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos sc.Tpos sc.Mpos) (pow_pos sc.Rpos 4))
  linarith only [hh]

theorem mesh : (grid sc cells ordered).Mesh (63/10000) := by
  rw [show (63:ℝ)/10000 = (↑(630000:ℕ):ℝ)/sc.T by norm_num [sc]]
  exact mesh_check sc cells ordered 630000 (by decide +kernel)

def path := (grid sc cells ordered).playback (profile sc cells)
    (1/1000000000000) 1000000000000000 (by decide)

theorem continuous_witness :
    Round path ∧ impact path + (1229730213:ℝ)/50000000000 * expense path <
      -(6/10000000000000) := by
  have hb : F (2 * (63/10000 / (↑(1000000000000000:ℕ):ℝ))) ≤ 31/100000000000000 :=
    kernel_budget (by norm_num) (by norm_num) (by norm_num)
  have h := extended
  have hv := Tiles.finite_descent _ _ (s := 1229730213/50000000000)
    (r := 1/1000000000000) (a := 15/10000000000000)
    (by decide) mesh witness.1 h (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hb (by norm_num)
  refine ⟨hv.1,hv.2.trans_le ?_⟩
  linarith only [expense_lower]

end Impact.Fine
