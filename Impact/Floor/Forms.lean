import Impact.Floor.Tail
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h : ℝ}

-- The two operators use the density normalization on each cell.
def lead (h : ℝ) (z : Fin n → ℝ) (i : Fin n) :=
  rad h * ∑ j : Fin n, weight ((i:ℤ)-j)*z j
def lag (h : ℝ) (x : Fin n → ℝ) (j : Fin n) :=
  rad h * ∑ i : Fin n, weight ((i:ℤ)-j)*x i

def readX (w : Fin n → Mix) (i : Fin n) := (w i).x
def readZ (w : Fin n → Mix) (i : Fin n) := (w i).z

theorem len (hn : Step n h) (i : Fin n) : ((equal n hn.nat).cell i).len = h :=
  (length_equal _ _).trans hn.width

theorem entry (hn : Step n h) (i j : Fin n) :
    W ((equal n hn.nat).cell i) ((equal n hn.nat).cell j) = h*rad h*weight ((i:ℤ)-j) := by
  rw [first_grid hn,first_grid hn,tile_weight]

theorem front (hn : Step n h) (x z : Fin n → ℝ) :
    (equal n hn.nat).mat x z = ∑ i, h * (x i * lead h z i) := by
  simp only [Tiles.mat,entry hn,lead,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem back (hn : Step n h) (x z : Fin n → ℝ) :
    (equal n hn.nat).mat x z = ∑ j, h * (z j * lag h x j) := by
  rw [Tiles.mat,sum_comm]
  simp only [entry hn,lag,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rev_sub (i j : Fin n) :
    ((i.rev:Fin n):ℤ)-j.rev = (j:ℤ)-i := by
  simp only [Fin.val_rev]
  omega

theorem sum_lead (f : ℤ → ℝ) (hf : ∀ i, i < 0 → f i = 0) (i : Fin n) :
    (∑ j : Fin n, f ((i:ℤ)-j)) = ∑ j ∈ range (i.val+1), f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f ((i:ℤ)-j))]
  refine Eq.trans (sum_subset (range_mono (show i.val+1 ≤ n from i.isLt))
    (f:=fun j : ℕ => f ((i:ℤ)-j)) (fun j _ hj => ?_)).symm ?_
  · apply hf
    simp only [mem_range] at hj
    omega
  rw [←sum_range_reflect (fun j : ℕ => f j)]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  congr 1
  omega

theorem sum_lag (f : ℤ → ℝ) (hf : ∀ i, i < 0 → f i = 0) (i : Fin n) :
    (∑ j : Fin n, f ((j:ℤ)-i)) = ∑ j ∈ range (n-i.val), f j := by
  have he := sum_lead f hf i.rev
  rw [show i.rev.val+1=n-i.val from by simp only [Fin.val_rev]; omega] at he
  rw [←he,← Equiv.sum_comp Fin.revPerm (fun j : Fin n => f ((i.rev:ℤ)-j))]
  refine sum_congr rfl fun j _ => ?_
  exact congrArg f (rev_sub i j).symm

theorem lag_rev (h : ℝ) (x : Fin n → ℝ) (j : Fin n) :
    lag h x j = lead h (fun k => x k.rev) j.rev := by
  unfold lead lag
  rw [← Equiv.sum_comp Fin.revPerm
      (fun i : Fin n => weight ((j.rev:ℤ)-i)*x i.rev)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change _ = weight ((j.rev:ℤ)-i.rev)*x i.rev.rev
  rw [rev_sub,Fin.rev_rev]

end Impact.Floor
