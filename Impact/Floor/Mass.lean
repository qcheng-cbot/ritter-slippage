import Impact.Floor.Orient
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n k : ℕ} {h M : ℝ} {i j : Fin n} {z : Fin n → ℝ}

theorem rad_order {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : rad a ≤ rad b :=
  rad_mono (by rwa [abs_of_nonneg ha,abs_of_nonneg (ha.trans hab)])

theorem prefix_W (n : ℕ) : (∑ k ∈ range n, weight k) ≤ 3 * rad n := by
  have hc := sum_mul_sq_le_sq_mul_sq (range n) (fun k : ℕ => weight k)
    (fun _ : ℕ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hc
  have h0 := rad_nn n
  have ht := mul_le_mul_of_nonneg_right (energy_W n) (Nat.cast_nonneg (α:=ℝ) n)
  nlinarith only [h0,hc,ht,rad_root (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Real.sqrt_nonneg (n:ℝ))]

theorem bound_sum {f : Fin n → ℝ} (hz : ∀ j, |z j| ≤ M) :
    |∑ j, f j*z j| ≤ M*(∑ j, |f j|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,mul_comm M]
  exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)

theorem future_bound (h : ℝ) (hz : ∀ j, |z j| ≤ M) (i : Fin n) :
    |lag h z i| ≤ 3*M*rad ((↑(n-i.val):ℝ)*h) := by
  have hm := (abs_nonneg _).trans (hz i)
  rw [lag,abs_mul,abs_of_nonneg (rad_nn _)]
  apply (mul_le_mul_of_nonneg_left (bound_sum hz) (rad_nn _)).trans
  simp only [abs_of_nonneg (weight_nn _),sum_lag weight (fun _ => weight_zero),rad_mul]
  linarith only [mul_le_mul_of_nonneg_left (prefix_W (n-i.val)) (mul_nonneg hm (rad_nn h))]

def clip (k : ℕ) (t : ℤ) : ℝ := if t ≤ k then weight t else 0

theorem clip_sum (i : Fin n) (hk : k ≤ i.val) :
    (∑ l : Fin n, clip k ((i:ℤ)-l)) = ∑ l ∈ range (k+1), weight l := by
  have hz (t : ℤ) (ht : t<0) : clip k t = 0 := by simp [clip,weight_zero ht]
  rw [sum_lead _ hz]
  have hv : range (k+1) ⊆ range (i.val+1) := range_mono (by omega)
  rw [←sum_subset hv (f:=fun l : ℕ => clip k l) (by
    intro l _ hl
    simp only [mem_range] at hl
    exact if_neg (by omega))]
  apply sum_congr rfl
  intro l hl
  simp only [mem_range] at hl
  exact if_pos (by omega)

theorem clip_bound (hi : j.val ≤ i.val) (l : Fin n) :
    |weight ((i:ℤ)-l)-weight ((j:ℤ)-l)| ≤
    weight ((j:ℤ)-l) - weight ((i:ℤ)-l) + 2*clip (i.val-j.val) ((i:ℤ)-l) := by
  unfold clip
  split
  · apply abs_le.mpr
    constructor <;> linarith only [weight_nn ((i:ℤ)-l),weight_nn ((j:ℤ)-l)]
  next h =>
    rw [abs_of_nonpos (sub_nonpos.mpr (weight_anti (by omega) (by omega)))]
    linarith

end Impact.Floor
