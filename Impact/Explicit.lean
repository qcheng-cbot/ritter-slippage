import Impact.Certificate
import Impact.Witness
/-! Direct finite realizations of a lower certificate.
All the parameters and the rate itself are given, with no choice of an
unspecified sufficiently fine subdivision or appeal to a limit. -/
noncomputable section
namespace Impact

theorem kernel_budget {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x^3 ≤ (3*b/4)^4) : F x ≤ b := by
  have hp : (x ^ (3/4:ℝ))^4 = x^3 := by
    rw [← Real.rpow_mul_natCast hx, show (3/4:ℝ)*(↑(4:ℕ):ℝ) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
  have hq : x ^ (3/4:ℝ) ≤ 3*b/4 := by
    by_contra! h'
    exact (h.trans' hp.le).not_gt (pow_lt_pow_left₀ h' (by positivity) (by decide))
  rw [F,posPow_of_nonneg _ hx]
  linarith only [hq]

namespace Tiles
variable {ι : Type} [Fintype ι] (p : Grid ι) (w : ι → Mix)

theorem finite_descent {h s q b r a : ℝ} {n : ℕ} (hn : 0 < n)
    (hp : p.Mesh h) (hw : p.Balanced w) (hj : p.J w + q * p.D w < 0)
    (hr : 0 < r) (hr' : 0 < 1-2*r) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hF : F (2*(h/(n:ℝ))) ≤ b) (hc : b+s+a ≤ (1-2*r)^2 * q) :
    let v := p.playback w r n hn
    Round v ∧ impact v + s * expense v < -(a * p.D w) := by
  obtain ⟨hv,he,hi⟩ := p.playback_spec w hp hw hr n hn
  have hf : (1-2*r)^2 ≤ shape 2 r * shape 1 r := by
    rw [sq]
    exact mul_le_mul (shape_lower 2 hr) (shape_lower 1 hr) hr'.le (shape_nn _ _)
  have hh := mul_lt_mul_of_pos_left hj ((sq_pos_of_pos hr').trans_le hf)
  have hh' := mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right hf hq))
    (p.D_nn w)
  refine ⟨hv,?_⟩
  linarith only [hh, hh', mul_le_mul_of_nonneg_right hF (p.D_nn w),
    (abs_le.mp hi).2, mul_le_mul_of_nonneg_left he hs]

end Tiles

namespace Cert
theorem mesh_check (s : Scale) (L : List Rate) (hc : sequence s 0 L = true) (m : ℕ)
    (h : L.all (fun row => decide (row.dur ≤ m)) = true) :
    (grid s L hc).Mesh ((m:ℝ)/s.T) := by
  intro i
  have he := List.all_eq_true.mp h _ (L.get_mem i)
  have he' : (L.get i).dur ≤ m := of_decide_eq_true he
  rw [le_div_iff₀ s.Tpos, mul_comm, duration]
  exact_mod_cast he'
end Cert

namespace Witness
open Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem stronger : verify sc rates 2459441216 100000000000 boxes = true := by
  unfold verify
  rw [Bool.and_eq_true]
  exact ⟨by decide +kernel,allRows⟩

theorem ordered : sequence sc 0 rates = true := by decide +kernel

def schedule (n : ℕ) (hn : 0 < n) (r : ℝ) :=
  (grid sc rates ordered).playback (profile sc rates) r n hn

theorem charge_floor (e : sequence sc 0 rates = true) :
    2/5 ≤ (grid sc rates e).D (profile sc rates) := by
  have h : 2 * (sc.T * sc.M * sc.R^4) ≤
      5 * (rates.map (fun i => i.total sc)).sum := by decide +kernel
  have hh : (2:ℝ) * ((sc.T:ℝ) * sc.M * sc.R^4) ≤
      5 * (↑((rates.map (fun i => i.total sc)).sum : ℕ):ℝ) := by exact_mod_cast h
  rw [← profile_cost sc rates e] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos sc.Tpos sc.Mpos) (pow_pos sc.Rpos 4))
  linarith only [hh]

theorem run {n : ℕ} (hn : 0 < n) {s b r a : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) (hr' : 0 < 1-2*r) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hF : (2*((26/1000)/(n:ℝ)))^3 ≤ (3*b/4)^4)
    (hc : b+s+a ≤ (1-2*r)^2 * (2459441216/100000000000)) :
    Round (schedule n hn r) ∧ impact (schedule n hn r) + s * expense (schedule n hn r) < -(a*(2/5)) := by
  obtain ⟨e, hw, hj⟩ := verified_table sc rates _ _ boxes stronger
  have hp : (grid sc rates e).Mesh (26/1000) := by
    rw [show (26:ℝ)/1000 = (↑(2600000:ℕ):ℝ)/sc.T by norm_num [sc]]
    exact mesh_check sc rates e 2600000 (by decide +kernel)
  push_cast at hj
  have hv := Tiles.finite_descent _ _ hn hp hw hj hr hr' hs (by norm_num)
    (kernel_budget (by positivity) hb hF) hc
  exact ⟨hv.1,hv.2.trans_le (neg_le_neg (mul_le_mul_of_nonneg_left (charge_floor e) ha))⟩

def finePath := schedule 1000000000000 (by decide) (1/10000000000)
def shortPath := schedule 2000 (by decide) (1/1000)

theorem fine :
    Round finePath ∧ impact finePath + 24594412/1000000000 * expense finePath < -((4/1000000000000)*(2/5)) := by
  exact run (n:=1000000000000) (a:=4/1000000000000) (b:=146/1000000000000) (r:=1/10000000000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem short :
    Round shortPath ∧ impact shortPath + 24/1000 * expense shortPath < -((6/1000000)*(2/5)) := by
  exact run (n:=2000) (a:=6/1000000) (b:=49/100000) (r:=1/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end Witness
end Impact
