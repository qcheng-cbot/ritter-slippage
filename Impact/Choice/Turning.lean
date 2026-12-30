import Impact.Choice.Sides
/-! Away from the endpoints, a pure optimal strategy with nonvanishing
backward field can only have one direction on a smaller neighborhood. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

open Moving Strict

variable {x z : ℝ → ℝ} {c a M L u R d : ℝ}

theorem common (hx : Nice x) (hz : Nice z) :
    ∃ M, 0 < M ∧ Relax.Field M x ∧ Relax.Field M z := by
  obtain ⟨A,ha⟩ := hx
  obtain ⟨B,hb⟩ := hz
  have hu := ha.nn
  have hv := hb.nn
  exact ⟨A+B+1,by positivity,⟨ha.meas,fun t => by linarith [ha.bound t]⟩,
    ⟨hb.meas,fun t => by linarith [hb.bound t]⟩⟩

theorem safe (hx : Relax.Field M x) (ha : 0 < a) (hc : c ∈ Ioo (0:ℝ) 1)
    (hq : future x c ≠ 0) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ 2*R ≤ a ∧
      (∀ t ∈ win c (2*R), d ≤ t ∧ d ≤ 1-t) ∧
      ∀ t ∈ win c (2*R), |future x c|/2 ≤ |future x t| := by
  have he : 0 < |future x c|/2 := half_pos (abs_pos.mpr hq)
  have h : Continuous (fun t => 3*M*Real.sqrt |t-c|) := by fun_prop
  obtain ⟨δ,hδ,hu⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x:=c)) _ he
  let d := min c (1-c)/2
  have hd : 0 < d := half_pos (lt_min hc.1 (sub_pos.mpr hc.2))
  let R := min (min a d) δ/2
  have hr : 0 < R := by unfold R;positivity
  have h1 : 2*R ≤ d := by unfold R;linarith [(min_le_left (min a d) δ).trans (min_le_right a d)]
  have h2 : 2*R ≤ a := by unfold R;linarith [(min_le_left (min a d) δ).trans (min_le_left a d)]
  have hm (t) (ht : t ∈ win c (2*R)) : d ≤ t ∧ d ≤ 1-t := by
    have h3 : 2*d ≤ c := by unfold d;linarith [min_le_left c (1-c)]
    have h4 : 2*d ≤ 1-c := by unfold d;linarith [min_le_right c (1-c)]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨R,d,hr,hd,h2,hm,?_⟩
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 :=
    ⟨hd.le.trans (hm t ht).1,by linarith [(hm t ht).2]⟩
  have hd' : 2*R ≤ δ := by unfold R;linarith [min_le_right (min a d) δ]
  have hb := hu (x:=t) (by rw [Real.dist_eq];exact (win_iff.mp ht).trans_le hd')
  simp only [Real.dist_eq,sub_self,abs_zero,Real.sqrt_zero,mul_zero,sub_zero] at hb
  have hp := (future_mod hx (Ioo_subset_Icc_self hc) ht').trans_lt
    ((le_abs_self _).trans_lt hb)
  linarith only [hp,abs_sub_abs_le_abs_sub (future x c) (future x t)]

theorem lower (hz : Relax.Field M z) (hM : 0 < M)
    (hc : c ∈ Ioo (0:ℝ) 1) (hq : future x c ≠ 0) (L : ℝ) :
    ∃ m, 0 < m ∧ ∀ t ∈ Icc (0:ℝ) 1, |future x c|/2 ≤ |future x t| →
      Wins (past z t+L) (future x t) (z t) → m ≤ |z t| := by
  let D := 4*M+|past z c+L|
  have hd : 0 < D := by unfold D;positivity
  refine ⟨(|future x c|/2)/slopeCeiling D,
    div_pos (half_pos (abs_pos.mpr hq)) (slope_pos hd),?_⟩
  intro t ht hf hw
  have hu : Real.sqrt |t-c| ≤ 1 := by
    rw [Real.sqrt_le_iff];refine ⟨zero_le_one,?_⟩
    rw [abs_le];constructor <;> linarith [ht.1,ht.2,hc.1,hc.2]
  have hy := (past_mod hz (Ioo_subset_Icc_self hc) ht).trans
    (mul_le_of_le_one_right (by positivity) hu)
  have hv : |past z t+L| ≤ D := by
    have he := abs_sub_abs_le_abs_sub (past z t+L) (past z c+L)
    rw [add_sub_add_right_eq_sub,abs_sub_comm] at he
    unfold D;linarith
  exact hw.away hd ((hz.bound _).trans (by unfold D;linarith [abs_nonneg (past z c+L)])) hv hf

theorem one_way {m : ℝ → Mix} (hm : Schedule M m) (hz : I m + threshold*(A m+B m) = 0)
    (hc : c ∈ Ioo (0:ℝ) 1) (hq : future (X m) c ≠ 0) (ha : 0 < a)
    (hp : ∀ᵐ t ∂μ, t ∈ win c a → Pure (m t)) : OneWay (X m) c := by
  obtain ⟨D,hD,hx,hr⟩ := common (x:=X m) (z:=Z m) ⟨_,hm.x⟩ ⟨_,hm.z⟩
  obtain ⟨L,hL⟩ := support hm hz
  obtain ⟨R,d,hR,hd,hu,hi,hf⟩ := safe hx ha hc hq
  obtain ⟨p,hp',hb⟩ := lower hr hD hc hq L
  apply Zone.one_way (z:=Z m) (L:=L) (R:=R) (m:=p) (M:=D) (d:=d)
  refine ⟨hx,hr,hR,hd,hp',hD,hi,?_⟩
  filter_upwards [(ae_restrict_iff' unit.meas).mp hL,(ae_restrict_iff' unit.meas).mp hp]
    with t hs ht
  intro hw
  have hu' : t ∈ unit.dom := ⟨hd.trans_le (hi t hw).1,by change t ≤ 1;linarith [(hi t hw).2]⟩
  have hn := (half_pos (abs_pos.mpr hq)).trans_le (hf t hw)
  obtain ⟨hw',hx'⟩ := (hs hu').deterministic (abs_pos.mp hn) (ht hu' (win_mono hu hw))
  exact ⟨hw',hx',hb t (unit.sub hu') (hf t hw) hw'⟩

end Impact.Choice
