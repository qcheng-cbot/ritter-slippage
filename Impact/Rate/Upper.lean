import Impact.Rate.Restricted
/-! Matching rate by compression and continuous playback, using
exactly one pair of pulses per mesh cell. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {P : Class} {M n : ℕ} {s : ℝ}

theorem unit_mesh (hn : 0 < n) : (Tiles.uniform unit n hn).Mesh (1/n) := by
  intro i
  rw [Tiles.uniform_len,unit_len]

theorem play_safe (h : Range P) (ha : allowed P M s)
    (hn : 0 < n) (hM : 2*n ≤ M) (w : Fin n → Mix)
    (hw : (Tiles.uniform unit n hn).Balanced w) :
    let p := Tiles.uniform unit n hn
    0 ≤ p.J w + (s+F (2*(1/n)))*p.D w := by
  let p := Tiles.uniform unit n hn
  have hl : Tendsto (fun j => shape 2 (step j)*shape 1 (step j)*p.J w +
      (s+F (2*(1/n)))*p.D w) atTop (𝓝 (p.J w+(s+F (2*(1/n)))*p.D w)) := by
    simpa only [one_mul] using (((shape_lim 2).mul (shape_lim 1)).mul_const (p.J w)).add_const
      ((s+F (2*(1/n)))*p.D w)
  apply ge_of_tendsto' hl
  intro j
  let v := p.play w (step j)
  obtain ⟨hv,he,hx,hz⟩ := p.play_spec w hw (step_pos j)
  have hs : 0 ≤ impact v + s * expense v := by
    have heq : EqOn v v (Icc 0 1) := fun _ _ => rfl
    rw [impact_triangle hv.1 heq,expense_eq heq]
    exact ha.2 v (h.lower v hv) (play_blocks hn hM w (step_pos j))
  have hh := coarse p (unit_mesh hn) hv.1 _ _ hx hz
  rw [Tiles.mat_mul] at hh
  have hb : |impact v - shape 2 (step j)*shape 1 (step j)*p.J w| ≤
      F (2*(1/n))*p.D w := hh.trans (mul_le_mul_of_nonneg_left he (F_nn _))
  change expense v ≤ p.D w at he
  linarith only [(abs_le.mp hb).2,hs,mul_le_mul_of_nonneg_left he ha.1]

theorem mesh_gap (h : Range P) (hn : 0 < n) (hM : 2*n ≤ M) :
    threshold-fee P M ≤ 2*F (2*(1/n)) := by
  have hl := threshold_le ((Tiles.uniform unit n hn).upper (unit_mesh hn)
    (add_nonneg (h.nn M) (F_nn (2*(1/n)))) (play_safe h (h.at_fee M) hn hM))
  linarith only [hl]

theorem six : (6:ℝ)^(3/4:ℝ) ≤ 4 := by
  by_contra! h
  have hh := pow_lt_pow_left₀ h (by norm_num) (by decide : (4:ℕ) ≠ 0)
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6),
    show (3/4:ℝ)*((4:ℕ):ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
  norm_num at hh

theorem mesh_price (hn : 0 < n) (hM : 0 < M) (h : M ≤ 3*n) :
    2 * F (2*(1/n)) ≤ 11/power M := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (M:ℝ) := by positivity
  have ht : (M:ℝ) ≤ 3*n := by exact_mod_cast h
  have he : 2*(1/(n:ℝ)) ≤ 6/(M:ℝ) := by field_simp;linarith only [ht]
  refine (mul_le_mul_of_nonneg_left (F_mono he) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [F,posPow_of_nonneg _ (by positivity),Real.div_rpow (by norm_num) hm'.le,power,
    ←mul_div_assoc,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [six]) (by positivity)

theorem upper_bound (h : Range P) (hM : 0 < M) : threshold - fee P M ≤ 11/power M := by
  rcases eq_or_ne M 1 with h1|h1
  · subst M
    simp only [power,Nat.cast_one,Real.one_rpow,div_one]
    linarith only [h.nn 1,threshold_basic]
  have hn : 0 < M/2 := by omega
  exact (mesh_gap h hn (by omega)).trans (mesh_price hn hM (by omega))

theorem sharp_order :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Class, Range P → ∀ M : ℕ, 0 < M →
      c/power M ≤ threshold-fee P M ∧ threshold-fee P M ≤ 11/power M := by
  obtain ⟨c,hc⟩ : ∃ c, GapBound c := scaled_gap
  exact ⟨c,hc.1,fun _ h _ hM => ⟨lower_bound h hc hM,upper_bound h hM⟩⟩

end Impact.Rate

