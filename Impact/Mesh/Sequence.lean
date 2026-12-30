import Impact.Mesh.Lags
/-! All sums over the integer lattice below are finite. The extended
indexing just keeps translations and the two parities explicit. -/
noncomputable section
namespace Impact.Mesh
variable {f g : ℤ → ℝ} {j : ℤ} {n : ℕ}

def Short (f : ℤ → ℝ) := ∃ n, Supported n f

theorem Short.sum (hf : Short f) : Summable f := by
  obtain ⟨n,h⟩ := hf
  apply summable_of_ne_finset_zero (s:=Finset.Icc (-(n:ℤ)) n)
  intro i hi
  simp only [Finset.mem_Icc] at hi
  exact h _ (by omega)

theorem Short.add (hf : Short f) (hg : Short g) : Short fun i => f i + g i := by
  obtain ⟨n,h⟩ := hf
  obtain ⟨m,k⟩ := hg
  refine ⟨n+m,fun i hi => ?_⟩
  dsimp only
  rw [h i (by omega),k i (by omega),add_zero]

theorem Short.mul (hf : Short f) (g : ℤ → ℝ) : Short fun i => f i*g i := by
  obtain ⟨n,h⟩ := hf
  exact ⟨n,fun i hi => by dsimp only; rw [h _ hi,zero_mul]⟩

theorem Short.left (hf : Short f) (g : ℤ → ℝ) : Short fun i => g i*f i := by
  obtain ⟨n,h⟩ := hf
  exact ⟨n,fun i hi => by dsimp only; rw [h _ hi,mul_zero]⟩

theorem Short.shift (hf : Short f) (j : ℤ) : Short fun i => f (i+j) := by
  obtain ⟨n,h⟩ := hf
  exact ⟨n+j.natAbs,fun _ hi => h _ (by omega)⟩

theorem Short.even (hf : Short f) : Short fun i => f (2*i) := by
  obtain ⟨n,h⟩ := hf
  exact ⟨n,fun _ hi => h _ (by omega)⟩

theorem Short.dbl (hf : Short f) (j : ℤ) : Short fun i => f (2*i+j) := (hf.shift j).even

theorem trans_sum (f : ℤ → ℝ) (j : ℤ) :
    (∑' i : ℤ, f (i+j)) = ∑' i : ℤ, f i := (Equiv.addRight j).tsum_eq f

private def eo : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun j => 2*j) (fun j => 2*j+1)
  invFun j := if j%2 = 0 then Sum.inl (j/2) else Sum.inr (j/2)
  left_inv := by
    rintro (i|i) <;> simp only [Sum.elim_inl,Sum.elim_inr]
    · rw [if_pos (by omega),show 2*i/2=i by omega]
    · rw [if_neg (by omega),show (2*i+1)/2=i by omega]
  right_inv := by
    intro i
    dsimp only
    split <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> omega

theorem split_sum (h : Short f) :
    (∑' i, f i) = (∑' i : ℤ, f (2*i)) + ∑' i : ℤ, f (2*i+1) := by
  rw [← eo.tsum_eq f]
  exact Summable.tsum_sum (f:=f ∘ eo) h.even.sum (h.dbl 1).sum

theorem split_left (h : Short f) :
    (∑' i, f i) = (∑' i : ℤ, f (2*i)) + ∑' i : ℤ, f (2*i-1) := by
  rw [split_sum h]
  congr 1
  rw [← trans_sum (fun i => f (2*i-1)) 1]
  apply tsum_congr
  intro i
  rw [show 2*(i+1)-1=2*i+1 by ring]

def corr (h : ℝ) (x z : ℤ → ℝ) (j : ℤ) := h * ∑' i, x (i+j)*z i

def bill (h : ℝ) (x z : ℤ → ℝ) := Phase.rad h * ∑' j, weight j * corr h x z j

def Packed (n : ℕ) (x : ℤ → ℝ) := ∀ i : ℤ, i < 0 ∨ (n:ℤ) < i → x i = 0

theorem Packed.short (hx : Packed n f) : Short f :=
  ⟨n,fun _ hi => hx _ (by omega)⟩

theorem Packed.corr (hx : Packed n f) (hz : Packed n g) (h : ℝ) :
    Supported n (Mesh.corr h f g) := by
  intro j hj
  have e : ∀ i, f (i+j)*g i = 0 := by
    intro i
    by_cases hi : i < 0 ∨ (n:ℤ) < i
    · rw [hz _ hi,mul_zero]
    rw [hx _ (by omega),zero_mul]
  simp [Mesh.corr,e]

theorem Short.corr (hx : Short f) (hz : Short g) (h : ℝ) :
    Short (Mesh.corr h f g) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hz
  refine ⟨n+m, fun j hj => ?_⟩
  have e : ∀ i, f (i+j)*g i = 0 := by
    intro i
    by_cases hi : i < -(m:ℤ) ∨ (m:ℤ) < i
    · rw [hm _ hi,mul_zero]
    rw [hn _ (by omega),zero_mul]
  simp [Mesh.corr,e]

end Impact.Mesh
