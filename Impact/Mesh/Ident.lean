import Impact.Mesh.Trim
/-! Identification of the integer lattice expression with the causal
cost on actual time cells. -/
noncomputable section
namespace Impact.Mesh
open Phase Relax
variable {c : Cell} {m n : ℕ} {x z : ℤ → ℝ} {h a : ℝ}

def OnGrid (m : ℕ) (x : ℤ → ℝ) := ∀ i, i < 0 ∨ (m:ℤ) ≤ i → x i = 0

theorem sum_on (hx : OnGrid m x) :
    (∑' i, x i) = ∑ i : Fin m, x i := by
  let f := fun i : Fin m => (i.val:ℤ)
  have hin : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    unfold f at hij
    exact_mod_cast hij
  have he : ∀ i ∉ Finset.univ.image f, x i = 0 := by
    intro i hi
    apply hx
    by_contra! hb
    exact hi (Finset.mem_image.mpr ⟨⟨i.toNat,by omega⟩, Finset.mem_univ _,by unfold f;dsimp;omega⟩)
  rw [tsum_eq_sum he,Finset.sum_image hin.injOn]

theorem int_identity (hx : OnGrid m x) (hz : OnGrid m z) (h : ℝ) :
    bill h x z = h*rad h *
      ∑ i : Fin m, ∑ j : Fin m, weight ((i:ℤ)-(j:ℤ))*x i*z j := by
  let w (i : Fin m) (j : ℤ) := weight j * (x (↑i+j)*z i)
  have ha (j : ℤ) : weight j*corr h x z j = h*∑ i : Fin m, w i j := by
    have hq : OnGrid m (fun i => x (i+j)*z i) :=
      fun i hi => by simp only [hz i hi,mul_zero]
    rw [corr,sum_on hq]
    unfold w
    rw [←Finset.mul_sum]
    ring
  have hb (i : Fin m) (_ : i ∈ Finset.univ) : Summable (w i) := by
    have hs : Short x := ⟨m,fun _ hi => hx _ (by omega)⟩
    have hv : Short (fun j => x (↑i+j)) := by
      simp only [add_comm (↑i:ℤ)]
      exact hs.shift _
    exact ((hv.mul (fun _ => z i)).left weight).sum
  have hc (i : Fin m) :
      (∑' j, w i j) = ∑ j : Fin m, weight ((j:ℤ)-(i:ℤ))*x j*z i := by
    rw [← trans_sum (w i) (-(i:ℤ))]
    have he (j : ℤ) : w i (j+ -↑i) = weight (j-↑i)*x j*z i := by
      unfold w
      rw [← sub_eq_add_neg,add_sub_cancel,← mul_assoc]
    simp_rw [he]
    apply sum_on (x:=fun j => weight (j-↑i)*x j*z i)
    intro j hj
    simp only [hx j hj,mul_zero,zero_mul]
  unfold bill
  simp_rw [ha]
  rw [tsum_mul_left,Summable.tsum_finsetSum hb]
  simp_rw [hc]
  rw [Finset.sum_comm]
  ring

theorem tile_weight (hh : 0 < h) (a : ℝ) (i j : ℤ) :
    W (tile hh a i) (tile hh a j) = h * rad h * weight (i-j) := by
  simp only [W,tile,weight,node,Int.cast_sub,Int.cast_add,Int.cast_one]
  rw [show ((i:ℝ)+1)*h-a-(j*h-a)=h*(i-j+1) by ring,
    show ((i:ℝ)+1)*h-a-((j+1)*h-a)=h*(i-j) by ring,
    show (i:ℝ)*h-a-(j*h-a)=h*(i-j) by ring,
    show (i:ℝ)*h-a-((j+1)*h-a)=h*(i-j-1) by ring]
  simp only [P_scale hh.le]
  ring

theorem identify (p : Tiles c (Fin m)) (hh : 0 < h) (a : ℝ)
    (he : ∀ i : Fin m, p.cell i = tile hh a i) (hx : OnGrid m x) (hz : OnGrid m z) :
    bill h x z = mixed p (fun i => x i) p (fun i => z i) := by
  rw [int_identity hx hz,mixed]
  simp only [he,tile_weight,Finset.mul_sum,mul_assoc]

end Impact.Mesh
