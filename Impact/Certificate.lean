import Impact.Checker
import Impact.Threshold
/-!
Soundness of the natural-number test. No numerical assumption, root
approximation or membership of a floating-point candidate is trusted.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Cert

theorem sum_list {α : Type} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ i, f (L.get i) := by
  calc
    (L.map f).sum = ((List.ofFn L.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn,List.sum_ofFn]; rfl

theorem nsum (L : List Rate) (f : Rate → ℕ) :
    ((L.map f).sum:ℝ) = ∑ i, (f (L.get i):ℝ) := by
  rw [Nat.cast_list_sum,List.map_map,sum_list]
  rfl

variable (s : Scale)

def edge : List Rate → ℕ → ℕ
  | [],_ => s.T
  | i::_,0 => i.l
  | _::js,k+1 => edge js k

theorem edge_end (L : List Rate) : edge s L L.length = s.T := by
  induction L with
  | nil => rfl
  | cons i L ih => exact ih

theorem edge_start {L : List Rate} {t : ℕ} (h : sequence s t L = true) : edge s L 0 = t := by
  cases L with
  | nil => simp [sequence] at h;exact h.symm
  | cons i L => simp only [sequence,Bool.and_eq_true,beq_iff_eq] at h; exact h.1.1

theorem adjacent {L : List Rate} {t : ℕ} (h : sequence s t L = true) (k : ℕ) (hk : k < L.length) :
    edge s L k = L[k].l ∧ edge s L (k+1) = L[k].r ∧ L[k].l < L[k].r := by
  induction L generalizing k t with
  | nil => simp at hk
  | cons i L ih =>
    simp only [sequence,Bool.and_eq_true,decide_eq_true_eq] at h
    cases k with
    | zero => exact ⟨rfl,edge_start s h.2,h.1.2⟩
    | succ k => exact ih h.2 k (Nat.lt_of_succ_lt_succ hk)

def grid (L : List Rate) (hl : sequence s 0 L = true) : Grid (Fin L.length) :=
  Tiles.chain unit L.length (fun i => (edge s L i:ℝ)/s.T)
    (by simp [edge_start s hl, unit]) (by simp [edge_end, unit,s.Tpos.ne'])
    (by
      intro i hi
      obtain ⟨a,b,h⟩ := adjacent s hl i hi
      dsimp only
      rw [a,b]
      exact div_lt_div_of_pos_right (by exact_mod_cast h) s.Tpos)

variable (L : List Rate) (hl : sequence s 0 L = true)
def profile (i : Fin L.length) := (L.get i).mix s

theorem ends (i : Fin L.length) :
    ((grid s L hl).cell i).a = ((L.get i).l:ℝ) / s.T ∧
    ((grid s L hl).cell i).b = ((L.get i).r:ℝ) / s.T ∧
    (L.get i).l < (L.get i).r := by
  obtain ⟨a,b,h⟩ := adjacent s hl i i.isLt
  simp only [grid,Tiles.chain,List.get_eq_getElem,a,b,h,and_self]

theorem duration (i : Fin L.length) :
    (s.T:ℝ) * ((grid s L hl).cell i).len = (L.get i).dur := by
  obtain ⟨a,b,h⟩ := ends s L hl i
  rw [Cell.len,a,b,← sub_div, mul_div_cancel₀ _ s.Tpos.ne',Rate.dur,Nat.cast_sub h.le]

theorem width (i j : Fin L.length) :
    (s.H:ℝ) * W ((grid s L hl).cell i) ((grid s L hl).cell j) =
    weight s (L.get i) (L.get j) := by
  obtain ⟨a,b,_⟩ := ends s L hl i
  obtain ⟨c,d,_⟩ := ends s L hl j
  rw [W,a,b,c,d,weight]
  unfold Scale.corner
  ring

theorem profile_balanced (h : (L.map (fun i => i.pos s)).sum = (L.map (fun i => i.neg s)).sum) :
    (grid s L hl).Balanced (profile s L) := by
  have hh := congrArg (fun x : ℕ => (x:ℝ)) h
  dsimp only at hh
  rw [nsum,nsum] at hh
  have hn := mul_pos s.Tpos (mul_pos s.Mpos (pow_pos s.Rpos 2))
  unfold Tiles.Balanced
  apply mul_left_cancel₀ hn.ne'
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans ?_ (sub_eq_zero.mpr hh)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [profile,Rate.pos,Rate.neg,Nat.cast_mul]
  rw [← mul_sub,← Rate.X, ← Rate.mix_X, ← duration s L hl i]
  ring

theorem profile_cost :
    (s.T:ℝ) * s.M * s.R^4 * (grid s L hl).D (profile s L) =
      (L.map (fun i => i.total s)).sum := by
  rw [Tiles.D,Finset.mul_sum,nsum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [profile,Rate.total,Nat.cast_mul]
  rw [← Rate.mix_cost, ← duration s L hl i]
  ring

theorem profile_charge (qs : List (List Box)) (h : rows s L L qs = true) :
    (s.H:ℝ) * s.M^2 * s.R^3 * (grid s L hl).J (profile s L) ≤
      ((L.map Rate.plus).sum:ℝ) - (L.map Rate.minus).sum := by
  rw [Tiles.J,Tiles.mat,Finset.mul_sum,nsum,nsum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he := rows_valid s L L qs h _ (L.get_mem i)
  rw [sum_list] at he
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) he
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [charge,profile]
  rw [← Rate.mix_X,← Rate.mix_Z,← width s L hl i j]
  ring

theorem verified_table (a b : ℕ) (qs : List (List Box)) (h : verify s L a b qs = true) :
    ∃ hc : sequence s 0 L = true, (grid s L hc).Balanced (profile s L) ∧
      (grid s L hc).J (profile s L) + (a:ℝ)/b * (grid s L hc).D (profile s L) < 0 := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hc := h.1.1.1.1
  have hb : (0:ℝ) < b := by exact_mod_cast h.1.1.1.2
  have hh : (b:ℝ)*s.T*s.R * (L.map Rate.plus).sum +
      a*(s.H:ℝ)*s.M * (L.map (fun i => i.total s)).sum <
      b*(s.T:ℝ)*s.R * (L.map Rate.minus).sum := by exact_mod_cast h.1.2
  have hp := profile_charge s L hc qs h.2
  have hp' := mul_le_mul_of_nonneg_left hp (mul_pos (mul_pos hb s.Tpos) s.Rpos).le
  rw [← profile_cost s L hc] at hh
  refine ⟨hc,profile_balanced s L hc h.1.1.2,?_⟩
  have hT := s.Tpos
  have hR := s.Rpos
  have hM := s.Mpos
  have hH := s.Hpos
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s.T:ℝ)*s.R^4*s.H*s.M^2*b by positivity)
  rw [mul_zero,mul_add]
  have H : (s.T:ℝ)*s.R^4*s.H*s.M^2*b * ((a:ℝ)/b * (grid s L hc).D (profile s L)) =
      a*(s.H:ℝ)*s.M * ((s.T:ℝ)*s.M*s.R^4 * (grid s L hc).D (profile s L)) := by
    field_simp
  rw [H]
  linarith only [hh,hp']

theorem verify_sound (a b : ℕ) (qs : List (List Box)) (h : verify s L a b qs = true) :
    (a:ℝ)/b < threshold := by
  obtain ⟨hc,hb,hj⟩ := verified_table s L a b qs h
  exact Tiles.lower (grid s L hc) (profile s L) hb hj

end Cert
end Impact
