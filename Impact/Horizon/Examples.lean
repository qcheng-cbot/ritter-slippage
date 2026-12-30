import Impact.Horizon.Answer

/-! Values directly relevant to the benchmark. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Horizon

theorem unit_cut : cutoff 1 1 = Ritter.critical := by
  rw [cutoff,tilt,Real.one_rpow,one_mul,one_mul,Ritter.critical_eq]

theorem ray (s : ℝ) (hs : 0 < s) :
    values 1 1 s s = Ioi ((s^2 - Ritter.critical^2) / s) := by
  rw [all_prices zero_lt_one zero_lt_one hs,floorCost,unit_cut]
  have e : s - Ritter.critical^2/s = (s^2 - Ritter.critical^2)/s := by
    field_simp
  rw [e]

theorem reserve_per_volume {v : ℝ → ℝ} (h : roundTrip 1 v) (hn : active 1 v) :
    (318976:ℝ)/1000000000 * gross 1 v < total 1 1 (1/40) (1/40) v := by
  have hu := bounds.2
  rw [upper] at hu
  push_cast at hu
  have hm : 0 < Ritter.critical := unit_cut ▸ cutoff_pos zero_lt_one zero_lt_one
  have hw := (sq_le_sq₀ hm.le (by norm_num : (0:ℝ) ≤ 2484/100000)).2 hu
  have ha := strict_cost zero_lt_one zero_lt_one (by norm_num : (0:ℝ) < 1/40) h hn (1/40)
  rw [floorCost,unit_cut] at ha
  apply (lt_div_iff₀ (positive zero_lt_one h hn).2).1
  change 318976/1000000000 < average 1 1 (1/40) (1/40) v
  linarith only [ha,hw]

theorem scaled_witness {T κ s : ℝ} (ht : 0 < T) (hk : 0 < κ)
    (hs : s ≤ κ*T^(3/4:ℝ) * (2459461718255/100000000000000)) :
    let u := long T Lag.Instance.edgePath
    roundTrip T u ∧ total T κ s s u < -(16/100000000000000000) * T * (κ*T^(3/4:ℝ)) := by
  have hc := tilt_pos ht hk
  have he := Lag.Instance.edge_margin
  let x := s / tilt T κ
  have hx : x ≤ 2459461718255/100000000000000 := (div_le_iff₀ hc).2
    (by rw [mul_comm];exact hs)
  obtain ⟨hv,hcst⟩ := Ritter.explicit_cost
    (show Round Lag.Instance.edgePath ∧ impact Lag.Instance.edgePath +
      x * expense Lag.Instance.edgePath < -(16/100000000000000000) from
    ⟨he.1,(add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (expense_nn _))).trans_lt he.2⟩)
  dsimp only
  rw [trips ht,shorten ht,total_eq ht,shorten ht]
  refine ⟨hv,?_⟩
  have eq : tilt T κ * x = s := mul_div_cancel₀ _ hc.ne'
  have hi := mul_lt_mul_of_pos_left hcst (mul_pos ht hc)
  unfold Ritter.cost at hi
  rw [show κ*T^(3/4:ℝ) = tilt T κ from rfl]
  calc
    _ = T * tilt T κ * (triangle Lag.Instance.edgePath + x *
        (Ritter.A Lag.Instance.edgePath + Ritter.B Lag.Instance.edgePath)) := by
      rw [← eq]
      ring
    _ < _ := by linarith only [hi]

end Impact.Horizon

