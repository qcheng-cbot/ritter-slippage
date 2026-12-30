import Impact.Floor.Refine
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset Ritter
variable {n k : ℕ} {h s g L : ℝ} {w : Fin n → Mix}

theorem Small.near (hn : Small n h) :
    threshold-grid_threshold n hn.nat ≤ h/1000 := by
  have ha := (grid_cutoff hn.nat _).2 le_rfl
  have he := grid_bound hn.nat _ ha.1 ha.2
  rw [meshError,hn.toStep.width,rad_root hn.pos.le] at he
  have ht : Real.sqrt h ≤ 1/10^30 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num,hn.short.trans (tiny_small.trans (by norm_num))⟩
  linarith only [he,mul_le_mul_of_nonneg_left ht hn.pos.le,hn.pos]

theorem Small.double (hn : Small n h) :
    tiny/2*h^2 ≤ grid_threshold (n*2) (Nat.mul_pos hn.nat (by decide)) -
      grid_threshold n hn.nat := by
  have hk : 1 < n := by
    by_contra! ht
    have he : n=1 := by have := hn.nat;omega
    have hf := hn.eq
    rw [he,Nat.cast_one,one_mul] at hf
    linarith only [hf,hn.short,tiny_small]
  obtain _|m := n
  · omega
  obtain ⟨a,b,v,hv⟩ := regular hn.toStep rfl (by omega) hn.near (hn.short.trans tiny_small)
  have hm := Nat.mul_pos hn.nat (show 0 < 2 by decide)
  have hh := admissible hn.nat (show 0<2 by decide)
    ((grid_cutoff hm _).2 le_rfl) _ (moved_bal hn hv.champ.bal)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hn.amount (sq_nonneg h)).trans
    (improve_by hn hv (refine_mono hn.nat (by decide : 0 < 2))
      ((grid_cutoff hm _).1 (grid_threshold_safe hm)) hh)

def magnify : ℕ := 10^680
theorem magnify_pos : 0 < magnify := by unfold magnify;positivity
theorem tiny_eq : tiny = 1 / (magnify:ℝ) := by
  unfold tiny magnify
  rw [Nat.cast_pow,Nat.cast_ofNat]

theorem all_grids (hn : 0 < n) :
    tiny^3/(2*(n:ℝ)^2) ≤ threshold-grid_threshold n hn := by
  have ht := Step.of_nat hn
  have hs := substep ht magnify_pos
  have hh : Small (n*magnify) ((1/(n:ℝ))/magnify) := by
    refine ⟨hs,?_⟩
    rw [tiny_eq]
    exact div_le_div_of_nonneg_right ht.le (Nat.cast_nonneg _)
  have hg : tiny^3/(2*(n:ℝ)^2) = tiny/2*((1/(n:ℝ))/magnify)^2 := by
    rw [tiny_eq]
    ring
  rw [hg]
  exact hh.margin.trans (sub_le_sub_left (refine_mono hn magnify_pos) _)

end Impact.Floor
