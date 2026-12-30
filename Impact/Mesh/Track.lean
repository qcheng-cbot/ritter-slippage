import Impact.Mesh.Bill
/-! The two cells that may meet the horizon boundary are treated by
a counting bound. No optimality condition is used on those cells. -/
noncomputable section
open Finset
namespace Impact.Mesh
open Phase
variable {x z : ℤ → ℝ} {n : ℕ} {h : ℝ} {j : ℤ}

structure Track (n : ℕ) (h : ℝ) (x z : ℤ → ℝ) : Prop where
  step : Step n h
  xp : Packed n x
  zp : Packed n z
  xb : ∀ i, |x i| ≤ 1200
  zb : ∀ i, |z i| ≤ 1200
  inside : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → i+2*j < n →
    ∃ y q δ : ℝ, 0 ≤ δ ∧ δ ≤ 10800*rad (j*h) ∧
      Hull y q δ (x i) (z i) ∧ Hull y q δ (x (i+j)) (z (i+j)) ∧
      Hull y q δ (x (i+2*j)) (z (i+2*j))

theorem Step.small (hn : Step n h) (hj : 1 ≤ j) (hj' : j ≤ n) :
    (j:ℝ)*h ≤ rad (j*h) := by
  have hj0 : 0 ≤ (j:ℝ) := by exact_mod_cast (show 0 ≤ j by omega)
  exact rad_small (mul_nonneg hj0 hn.pos.le)
    ((mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ n by exact_mod_cast hj') hn.pos.le).trans_eq hn.eq)

theorem step_charge (hn : Step n h) (hj : 1 ≤ j) (hj' : j ≤ n)
    (e : ℤ → ℝ)
    (hz : ∀ i, i < -2*j ∨ (n:ℤ) < i → e i = 0)
    (hb : ∀ i, e i ≤ 20000000)
    (hc : ∀ i, 1 ≤ i → i+2*j < n → e i ≤ 1500000000*rad (j*h)) :
    h * (∑' i, e i) ≤ 10000000000*rad (j*h) := by
  let A := Icc (-2*j) (n:ℤ)
  let L := Icc (-2*j) (0:ℤ)
  let U := Icc ((n:ℤ)-2*j) (n:ℤ)
  have ht := hn.nat
  have hl : L ⊆ A := by
    intro i hi
    simp only [A,L,mem_Icc] at hi ⊢
    omega
  have hu : U ⊆ A := by
    intro i hi
    simp only [A,U,mem_Icc] at hi ⊢
    omega
  have hn' : (#A:ℝ) ≤ 4*n := by
    unfold A
    rw [Int.card_Icc]
    exact_mod_cast (show (↑n+1- -2*j).toNat ≤ 4*n by omega)
  have hl' : (#L:ℝ) ≤ 3*j := by
    unfold L
    rw [Int.card_Icc]
    exact_mod_cast (show (((0:ℤ)+1- -2*j).toNat:ℤ) ≤ 3*j by omega)
  have hu' : (#U:ℝ) ≤ 3*j := by
    unfold U
    rw [Int.card_Icc]
    exact_mod_cast (show ((↑n+1-((n:ℤ)-2*j)).toNat:ℤ) ≤ 3*j by omega)
  have hp := rad_nn (j*h)
  have gh : ∑' i, e i ≤ ∑ i ∈ A, (1500000000*rad (j*h) +
      (if i ∈ L then (20000000:ℝ) else 0) + (if i ∈ U then (20000000:ℝ) else 0)) := by
    have ho : ∀ i ∉ A, e i = 0 := by
      intro i hi
      simp only [A,mem_Icc] at hi
      exact hz i (by omega)
    rw [tsum_eq_sum ho]
    apply sum_le_sum
    intro i hi
    simp only [A,L,U,mem_Icc] at hi ⊢
    split <;> split
    · linarith only [hp,hb i]
    · linarith only [hp,hb i]
    · linarith only [hp,hb i]
    · simpa using hc i (by omega) (by omega)
  have eq (V : Finset ℤ) (hv : V ⊆ A) :
      ∑ i ∈ A, (if i ∈ V then (20000000:ℝ) else 0) = (#V:ℝ)*20000000 := by
    rw [← sum_filter,show A.filter (fun i => i ∈ V) = V from filter_mem_eq_inter.trans
      (inter_eq_right.mpr hv),sum_const,nsmul_eq_mul]
  rw [sum_add_distrib,sum_add_distrib,eq _ hl,eq _ hu,sum_const,nsmul_eq_mul] at gh
  have g : ∑' i, e i ≤ 6000000000*n*rad (j*h)+120000000*j := by
    linarith only [gh,mul_le_mul_of_nonneg_right hn' hp,hl',hu']
  linarith only [hn.small hj hj',mul_le_mul_of_nonneg_left g hn.pos.le,
    congrArg (fun t => t * rad (j*h)) hn.eq,hp]

end Impact.Mesh
