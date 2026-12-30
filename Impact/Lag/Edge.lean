import Impact.Lag.Tape
import Impact.Lag.Path

noncomputable section
namespace Impact
namespace Lag.Instance
set_option maxHeartbeats 0

theorem checking_reserve :
    tape.test 384 scale 2459461718255046 100000000000000000 = true := by
  rw [Data.test,computed]
  decide +kernel

def edgePath :=
  trade checking_reserve 1000000000000000000 (by decide) (1/10000000000000000)

theorem edge_margin :
    Round edgePath ∧
    impact edgePath + 2459461718255/100000000000000 * expense edgePath <
      -(16/100000000000000000) := by
  have hT : scale.T = 131072 := rfl
  have hv := trade_bound checking_reserve (n:=1000000000000000000) (by decide)
    (r:=1/10000000000000000) (v:=2459461718255/100000000000000)
    (a:=40/100000000000000000) (δ:=2/100000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hT]; norm_num) (by norm_num)
  exact ⟨hv.1,hv.2.trans_le (by norm_num)⟩
end Lag.Instance

namespace Ritter
open Lag.Instance

theorem lag_reserve :
    (2459461718255046:ℝ)/100000000000000000 < threshold :=
  Lag.lower checking_reserve

theorem lag_edge (s : ℝ) (hs : s ≤ 2459461718255/100000000000000) :
    let v := edgePath
    Continuous v ∧ (∫ t in (0:ℝ)..1, v t) = 0 ∧
    (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t, (t-u)^(-1/4:ℝ) *
      (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
    s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|) <
        -(16/100000000000000000) := by
  apply Lag.loses_of edge_margin.1
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (expense_nn edgePath))).trans_lt
    edge_margin.2
end Ritter
end Impact
