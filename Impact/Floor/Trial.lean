import Impact.Floor.Energy
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Ritter
variable {n : ℕ} {h s : ℝ} {p : Grid (Fin n)} {w : Fin n → Mix}

structure Trial (p : Grid (Fin n)) (w : Fin n → Mix) : Prop where
  bal : p.Balanced w
  norm : p.A w = p.B w
  size : 1/40000 ≤ p.B w
  cap : p.B w ≤ 1

structure Champion (p : Grid (Fin n)) (s : ℝ) (w : Fin n → Mix) : Prop extends Trial p w where
  zero : p.J w+s*p.D w=0
  safe : ∀ u, p.Balanced u → 0 ≤ p.J u+s*p.D u
  low : 1/50 ≤ s
  high : s ≤ 1

theorem scale_trial (hp : p.Balanced w) (hs : 0 ≤ s) (he : p.J w+s*p.D w<0) :
    ∃ v, p.Balanced v ∧ p.A v = p.B v ∧ p.J v+s*p.D v < 0 := by
  have ht : p.J w < 0 := by linarith only [he,mul_nonneg hs (p.D_nn w)]
  have ha : 0 < p.A w := (p.A_nn w).lt_of_ne fun e =>
    ht.ne (p.J_zero w (Or.inl e.symm))
  have hb : 0 < p.B w := (p.B_nn w).lt_of_ne fun e =>
    ht.ne (p.J_zero w (Or.inr e.symm))
  let k := Real.sqrt (p.B w/p.A w)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hk2 : k^2*p.A w=p.B w := by
    rw [show k^2=p.B w/p.A w from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ ha.ne']
  refine ⟨_,p.balanced_mul w k hk.le hp,?_,?_⟩
  · rw [Tiles.A_mul,Tiles.B_mul]
    linarith only [congrArg (fun z => k^2*z) hk2]
  rw [Tiles.D_eq] at he ⊢
  rw [Tiles.J_mul,Tiles.A_mul,Tiles.B_mul]
  have hu : k^2*p.A w+p.B w ≤ k*(p.A w+p.B w) := by
    nlinarith only [hk2,congrArg (fun z => k*z) hk2,
      mul_nonneg (sq_nonneg (k-1)) (mul_pos hk ha).le]
  have hv : k*p.J w+s*(k^2*p.A w+p.B w)<0 := by
    linarith only [mul_neg_of_pos_of_neg hk he,mul_le_mul_of_nonneg_left hu hs]
  linarith only [mul_neg_of_pos_of_neg (sq_pos_of_pos hk) hv]

theorem seek (hn : Step n h) (hs : 1/50 ≤ s) (ht : s < grid_threshold n hn.nat) :
    ∃ v, Trial (equal n hn.nat) v ∧
      (equal n hn.nat).J v+s*(equal n hn.nat).D v < 0 := by
  have hs' : 0 ≤ s := by linarith
  have hbad := (grid_cutoff hn.nat s).not.mpr ht.not_ge
  simp only [GridSafe,hs',true_and] at hbad
  push Not at hbad
  obtain ⟨w,hw,he⟩ := hbad
  obtain ⟨v,hv,ha,hf⟩ := scale_trial hw hs' he
  have ht := (equal n hn.nat).variance v
  rw [ha] at ht
  exact ⟨v,⟨hv,ha,cheap hn _ hs hf,by nlinarith only [ht]⟩,hf⟩

end Impact.Floor
