import Impact.Realization
import Impact.Compression
/-!
Two-sided variational comparison. A finite table gives a lower bound
without loss. Conversely a bound on all mixtures on one mesh gives an
upper bound with an explicit mesh penalty.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

open Filter Topology

def step (n : ℕ) := 1 / ((n:ℝ)+1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem step_lim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem shape_lim (k : ℕ) : Tendsto (fun n => shape k (step n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun n => 1 - 2*step n) (h:=fun _ => 1) ?_ tendsto_const_nhds
    (fun n => shape_lower k (step_pos n)) (fun n => shape_le _ _)
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (step_lim.const_mul 2)

theorem F_lim : Tendsto (fun n => F (2*step n)) atTop (𝓝 0) := by
  have hh := (F_cont.tendsto _).comp (step_lim.const_mul 2)
  simpa only [mul_zero,F_zero le_rfl, Function.comp_def] using hh

variable {ι : Type} [Fintype ι] {s h : ℝ}

theorem Safe.table (hs : Safe s) (p : Grid ι) (w : ι → Mix) (hw : p.Balanced w) :
    0 ≤ p.J w + s * p.D w := by
  have hl : Tendsto (fun n => shape 2 (step n) * shape 1 (step n) * p.J w +
    F (2*step n) * p.D w + s * p.D w) atTop (𝓝 (p.J w + s * p.D w)) := by
    simpa only [one_mul,zero_mul,add_zero] using
      ((((shape_lim 2).mul (shape_lim 1)).mul_const (p.J w)).add
        (F_lim.mul_const (p.D w))).add_const (s * p.D w)
  apply ge_of_tendsto' hl
  intro n
  obtain ⟨v,hv,he,hm⟩ := p.recover w hw (step_pos n) (n+1) n.succ_pos
  rw [Nat.cast_add,Nat.cast_one] at hm
  unfold step at *
  have hm' := (abs_le.mp hm).2
  linarith only [hm',hs.2 v hv,mul_le_mul_of_nonneg_left he hs.1]

theorem Tiles.upper (p : Grid ι) (hp : p.Mesh h) (hs : 0 ≤ s)
    (H : ∀ w, p.Balanced w → 0 ≤ p.J w + s * p.D w) : Safe (s + F (2*h)) := by
  refine ⟨add_nonneg hs (F_nn _), fun v hv => ?_⟩
  obtain ⟨w,hw,he,hm⟩ := p.compress hp hv
  linarith only [H w hw, mul_le_mul_of_nonneg_left he hs, (abs_le.mp hm).1]

theorem unit_row_le {t : ℝ} (ht : t ∈ unit.dom) :
    unit.mass (fun u => G (t-u)) ≤ 4/3 := by
  rw [row]
  have he : F 1 = 4/3 := by simp [F,posPow]
  have h : t - unit.a ≤ 1 := by simpa [unit] using (show t ≤ 1 from ht.2)
  linarith [F_mono h, F_nn (t-unit.b)]

theorem unit_col_le {u : ℝ} (hu : u ∈ unit.dom) :
    unit.mass (fun t => G (t-u)) ≤ 4/3 := by
  rw [col]
  have he : F 1 = 4/3 := by simp [F,posPow]
  have h : unit.b - u ≤ 1 := sub_le_self _ (show 0 ≤ u from hu.1.le)
  linarith [F_mono h, F_nn (unit.a-u)]

theorem form_bound {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) :
    2 * |form unit unit x y| ≤ 4/3 * (unit.mass (fun t => x t ^ 2) +
      unit.mass (fun t => y t ^ 2)) := by
  have hh := res_abs unit unit 0 (fun _ _ _ _ => G_nn _) hx hy
  simp only [res,zero_mul,sub_zero] at hh
  refine hh.trans ?_
  rw [mul_add, form_eq _ _ (hx.pow 2) continuous_const,
    form_swap _ _ continuous_const (hy.pow 2)]
  simp only [mul_one]
  apply add_le_add
  · simpa only [zero_mul,sub_zero] using unit.bound_weight (hx.pow 2)
      (y:= fun t => unit.mass fun u => G (t-u)) (by simp only [row]; fun_prop)
      (fun _ => sq_nonneg _) 0 (4/3) (fun _ ht => by rw [sub_zero];exact unit_row_le ht)
  · simpa only [zero_mul,sub_zero] using unit.bound_weight (hy.pow 2)
      (y:= fun u => unit.mass fun t => G (t-u)) (by simp only [col]; fun_prop)
      (fun _ => sq_nonneg _) 0 (4/3) (fun _ hu => by rw [sub_zero];exact unit_col_le hu)

theorem basic_safe : Safe (2/3) := by
  refine ⟨by norm_num, fun v hv => ?_⟩
  have hh := form_bound hv.1 (y:=fun t => root (v t)) (by have := hv.1; fun_prop)
  simp only [root_sq] at hh
  change 2 * |impact v| ≤ 4/3 * expense v at hh
  linarith [neg_le_abs (impact v)]

def threshold : ℝ := sInf {s : ℝ | Safe s}

theorem threshold_le (hs : Safe s) : threshold ≤ s :=
  csInf_le (show BddBelow {s : ℝ | Safe s} from ⟨0,fun _ h => h.1⟩) hs

theorem below_threshold {t : ℝ} (h : ∀ s, Safe s → t ≤ s) : t ≤ threshold :=
  le_csInf (show {s : ℝ | Safe s}.Nonempty from ⟨_, basic_safe⟩) h

theorem threshold_nn : 0 ≤ threshold := below_threshold fun _ h => h.1
theorem threshold_basic : threshold ≤ 2/3 := threshold_le basic_safe

theorem threshold_safe : Safe threshold := by
  refine ⟨threshold_nn, fun v hv => ?_⟩
  rcases (expense_nn v).eq_or_lt with he|he
  · have hu := basic_safe.2 v hv
    rwa [← he,mul_zero,add_zero] at hu ⊢
  · have h : -impact v / expense v ≤ threshold := by
      apply below_threshold
      intro s hs
      exact (div_le_iff₀ he).2 (by linarith only [hs.2 v hv])
    linarith only [(div_le_iff₀ he).1 h]

theorem safe_iff (s : ℝ) : Safe s ↔ threshold ≤ s := by
  refine ⟨threshold_le, fun h => ⟨threshold_nn.trans h, fun v hv => ?_⟩⟩
  exact (threshold_safe.2 v hv).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right h (expense_nn v)) _)

theorem exact_cut (s : ℝ) : RitterSafe s ↔ threshold ≤ s :=
  (ritter_iff s).trans (safe_iff s)

theorem Tiles.lower (p : Grid ι) (w : ι → Mix) (hw : p.Balanced w)
    (hs : p.J w + s * p.D w < 0) : s < threshold := by
  by_contra! hh
  exact hs.not_ge (((safe_iff _).2 hh).table p w hw)

end Impact
