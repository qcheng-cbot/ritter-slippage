import Impact.Mesh.Rounded
/-! Cutoff for balanced tables with n equally long time cells. -/
noncomputable section
namespace Impact.Ritter
open Mesh
variable {n : ℕ} {s : ℝ}

def GridSafe (n : ℕ) (hn : 0 < n) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ w, (equal n hn).Balanced w →
    0 ≤ (equal n hn).J w + s*(equal n hn).D w

def grid_threshold (n : ℕ) (hn : 0 < n) := sInf {s : ℝ | GridSafe n hn s}

theorem grid_threshold_safe (hn : 0 < n) : GridSafe n hn threshold :=
  ⟨threshold_nn,threshold_safe.table _⟩

theorem grid_bound_below (hn : 0 < n) {t : ℝ}
    (H : ∀ s, GridSafe n hn s → t ≤ s) : t ≤ grid_threshold n hn :=
  le_csInf (show {s : ℝ | GridSafe n hn s}.Nonempty from ⟨_,grid_threshold_safe hn⟩) H

theorem grid_cutoff (hn : 0 < n) (s : ℝ) : GridSafe n hn s ↔ grid_threshold n hn ≤ s := by
  refine ⟨fun hs => csInf_le (show BddBelow {s : ℝ | GridSafe n hn s} from
    ⟨0,fun _ h => h.1⟩) hs,fun hs => ⟨(grid_bound_below hn fun _ h => h.1).trans hs,?_⟩⟩
  intro w hw
  rcases ((equal n hn).D_nn w).eq_or_lt with he|he
  · have hu := (grid_threshold_safe hn).2 _ hw
    rwa [← he,mul_zero,add_zero] at hu ⊢
  have h : -(equal n hn).J w / (equal n hn).D w ≤ grid_threshold n hn :=
    grid_bound_below hn fun t ht => (div_le_iff₀ he).2 (by linarith only [ht.2 w hw])
  linarith only [(div_le_iff₀ he).1 (h.trans hs)]

theorem grid_rate (hn : 0 < n) :
    0 ≤ threshold - grid_threshold n hn ∧
    threshold - grid_threshold n hn ≤ 198000000000000000/(n:ℝ)^(3/2:ℝ) := by
  refine ⟨sub_nonneg.mpr ((grid_cutoff hn _).1 (grid_threshold_safe hn)),?_⟩
  have he := (grid_cutoff hn _).2 le_rfl
  have ht := grid_bound hn _ he.1 he.2
  rw [meshError_eq hn] at ht
  rw [div_eq_mul_one_div (198000000000000000:ℝ)]
  linarith only [ht]

end Impact.Ritter
