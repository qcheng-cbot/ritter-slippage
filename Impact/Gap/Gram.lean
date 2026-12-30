import Impact.Gap.Graph
/-!
A computable certificate for a positive semidefinite matrix.
The error allowance is paid out of the diagonal; no numerical
eigensolver or floating point arithmetic is used.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

namespace Gram
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def inner (x y : κ → ℝ) := ∑ k, x k * y k

theorem psd (L : ι → κ → ℝ) (u : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, inner (L i) (L j) * u i * u j := by
  have he : (∑ i, ∑ j, inner (L i) (L j) * u i * u j) =
      ∑ k, (∑ i, L i k * u i)^2 := by
    simp only [inner,sum_mul]
    calc
      _ = ∑ i, ∑ k, ∑ j, L i k * L j k * u i * u j := by
        exact sum_congr rfl fun i _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        rw [sq,sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        ring
  rw [he]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem remainder {δ : ℝ} (hd : 0 ≤ δ) {r : ι → ι → ℝ} (hr : ∀ i j, |r i j| ≤ δ)
    (u : ι → ℝ) :
    -(Fintype.card ι * δ) * (∑ i, u i^2) ≤ ∑ i, ∑ j, r i j*u i*u j := by
  have e : -(Fintype.card ι * δ) * (∑ i, u i^2) =
      ∑ i, ∑ j, -(δ/2)*(u i^2+u j^2) := by
    simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [e]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have h1 := mul_le_mul_of_nonneg_right (hr i j) (mul_nonneg (abs_nonneg (u i)) (abs_nonneg (u j)))
  have h2 := mul_nonneg hd (sq_nonneg (|u i|-|u j|))
  rw [sub_sq,sq_abs,sq_abs] at h2
  have h3 := neg_le_abs (r i j * (u i*u j))
  rw [abs_mul,abs_mul] at h3
  linarith only [h1,h2,h3]

theorem accept [DecidableEq ι] {δ k : ℝ} {C : ι → ι → ℝ} {T : ι → ℝ}
    (L : ι → κ → ℝ) (hd : 0 ≤ δ)
    (h : ∀ i j, |(k - Edges C i j) + (if i=j then T i - Fintype.card ι*δ else 0) -
      inner (L i) (L j)| ≤ δ) :
    Positive T C k := by
  intro u
  let r := fun i j => (k-Edges C i j)+(if i=j then T i - Fintype.card ι*δ else 0) - inner (L i) (L j)
  have he : (∑ i, ∑ j, r i j*u i*u j) + (∑ i, ∑ j, inner (L i) (L j)*u i*u j) =
      (k*(∑ i, u i)^2 - ∑ i, ∑ j, Edges C i j * u i * u j) +
      ((∑ i, T i*u i^2) - (Fintype.card ι * δ) * (∑ i, u i^2)) := by
    calc
      _ = ∑ i, ∑ j, (k*u i*u j - Edges C i j*u i*u j +
           if i=j then T i*u i^2 - (Fintype.card ι * δ)*u i^2 else 0) := by
          rw [←sum_add_distrib]
          apply sum_congr rfl
          intro i _
          rw [←sum_add_distrib]
          apply sum_congr rfl
          intro j _
          unfold r
          split <;> subst_vars <;> ring
      _ = _ := by
          simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,Finset.mem_univ,if_true]
          simp only [←mul_sum,←sum_mul]
          ring
  linarith only [he,psd L u,remainder (r:=r) hd h u]

theorem rescale {k : ℝ} {T : ι → ℝ} {C : ι → ι → ℝ} (h : Positive T C k)
    {J : ℝ} (hj : 0 < J) :
    Positive (fun i => T i / J) (fun i j => C i j / J) (k/J) := by
  intro u
  have hs := div_le_div_of_nonneg_right (h u) hj.le
  rw [add_div] at hs
  simp only [sum_div, ←add_div,div_mul_eq_mul_div,Edges] at hs ⊢
  exact hs

end Gram
end Impact.Gap
