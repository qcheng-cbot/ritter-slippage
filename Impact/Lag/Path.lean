import Impact.Lag.Play

noncomputable section
namespace Impact.Lag
open Cert Set

variable {b : ℕ} {s : Scale} {d : Data} (h : d.test b s 2459461718255 100000000000000 = true)

def loses (v : ℝ → ℝ) (a margin : ℝ) : Prop :=
  Continuous v ∧ (∫ t in (0:ℝ)..1, v t) = 0 ∧
  triangle v + a * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|) < -margin

theorem loses_of {v : ℝ → ℝ} {a margin : ℝ} (hv : Round v)
    (hc : impact v + a * expense v < -margin) : loses v a margin := by
  have he : EqOn v v (Icc 0 1) := fun _ _ => rfl
  rw [impact_triangle hv.1 he,expense_eq he] at hc
  exact ⟨hv.1,(unit_eq he).symm.trans hv.2,hc⟩

include h

theorem short_spec (ht : s.T = 131072) :
    loses (trade h 8 (by decide) (1/10000)) (245/10000) (64/10000000) := by
  have hv := trade_bound h (n:=8) (by decide) (r:=1/10000) (v:=245/10000)
    (a:=16/1000000) (δ:=685/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ht]; norm_num) (by norm_num)
  apply loses_of hv.1
  exact hv.2.trans_le (by norm_num)

theorem medium_spec (ht : s.T = 131072) :
    loses (trade h 1000 (by decide) (1/100000)) (2459/100000) (7/10000000) := by
  have hv := trade_bound h (n:=1000) (by decide) (r:=1/100000) (v:=2459/100000)
    (a:=175/100000000) (δ:=184/100000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ht]; norm_num) (by norm_num)
  apply loses_of hv.1
  exact hv.2.trans_le (by norm_num)

theorem long_spec (ht : s.T = 131072) :
    loses (trade h 1000000000000000 (by decide) (1/100000000000000)) (245946171825/10000000000000) (18/1000000000000000) := by
  have hv := trade_bound h (n:=1000000000000000) (by decide) (r:=1/100000000000000) (v:=245946171825/10000000000000)
    (a:=45/1000000000000000) (δ:=2/1000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ht]; norm_num) (by norm_num)
  apply loses_of hv.1
  exact hv.2.trans_le (by norm_num)

end Impact.Lag
