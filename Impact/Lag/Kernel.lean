import Impact.Lag.Machine
import Impact.Threshold

noncomputable section
namespace Impact.Lag
open Cert
variable (s : Scale) (L : List Entry) (hn : L.length = s.T)

def grid : Grid (Fin L.length) :=
  Tiles.chain unit L.length (fun i => (i:ℝ)/s.T)
    (by simp [unit]) (by simp [hn,s.Tpos.ne',unit]) (by
      intro i _
      exact div_lt_div_of_pos_right (by push_cast; linarith) s.Tpos)

theorem unit_cell (i : Fin L.length) :
    ((grid s L hn).cell i).len = 1/s.T := by
  simp only [grid,Tiles.chain,Cell.len]
  push_cast
  ring

theorem mesh : (grid s L hn).Mesh (1/s.T) :=
  fun i => (unit_cell s L hn i).le

def profile (i : Fin L.length) := (L.get i).r.mix s

theorem balanced (hb : mass (·.xp s) L = mass (·.xm s) L) :
    (grid s L hn).Balanced (profile s L) := by
  rw [mass_sum,mass_sum] at hb
  have hh := congrArg (fun k : ℕ => (k:ℝ)) hb
  dsimp only at hh
  rw [Nat.cast_sum,Nat.cast_sum] at hh
  have h : (0:ℝ) < (s.T:ℝ)*s.M*s.R^2 := mul_pos (mul_pos s.Tpos s.Mpos) (pow_pos s.Rpos 2)
  unfold Tiles.Balanced
  apply mul_left_cancel₀ h.ne'
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans ?_ (sub_eq_zero.mpr hh)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (L.get i).r.X s
  rw [unit_cell,← Rate.mix_X,profile]
  have ht := s.Tpos
  field_simp

theorem budget : (s.T:ℝ) * s.M * s.R^4 * (grid s L hn).D (profile s L) =
    (mass (·.fee s) L:ℝ) := by
  rw [mass_sum,Nat.cast_sum,Tiles.D,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [unit_cell,Entry.fee,← Rate.mix_cost,profile]
  have ht := s.Tpos
  field_simp

def ready (s : Scale) (L : List Entry) :=
  (L.zipIdx 0).all (fun d => d.1.ok s d.2) = true

theorem ready_at (h : ready s L) (k : Fin L.length) :
    (L.get k).ok s k.val = true := by
  have hk : k.val < (L.zipIdx 0).length := by simp
  have ha := List.all_eq_true.mp h _ (List.getElem_mem hk)
  simpa only [List.getElem_zipIdx,zero_add,List.get_eq_getElem] using ha

theorem vanished (i j : ℕ) (h : i ≤ j) : s.corner i j = 0 := by
  rw [Scale.corner,P_zero]
  · simp
  · exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) s.Tpos.le)

theorem weight_interval (hr : ready s L) (i j : Fin L.length) :
    (lag (fun k => (L.get k).lo) i j:ℝ) ≤
      s.H * W ((grid s L hn).cell i) ((grid s L hn).cell j) ∧
    s.H * W ((grid s L hn).cell i) ((grid s L hn).cell j) ≤
      (lag (fun k => (L.get k).hi) i j:ℝ) := by
  have hw : (s.H:ℝ) * W ((grid s L hn).cell i) ((grid s L hn).cell j) =
      s.corner (i.val+1) j.val - s.corner (i.val+1) (j.val+1) -
      s.corner i.val j.val + s.corner i.val (j.val+1) := by
    simp only [W,grid,Tiles.chain,Scale.corner];ring
  rw [hw]
  by_cases hij : j.val ≤ i.val
  · let k : Fin L.length := ⟨i.val-j.val,by omega⟩
    let c := L.get k
    have ho : c.ok s (i.val-j.val) = true := ready_at s L hr k
    simp only [Entry.ok,Bool.and_eq_true,decide_eq_true_eq] at ho
    have ha : s.check (i.val+1-j.val) c.later = true := by
      rw [show i.val+1-j.val = i.val-j.val+1 by omega]; exact ho.1.1.1
    have hb : s.check (i.val+1-(j.val+1)) c.now = true := by
      rw [Nat.add_sub_add_right];exact ho.1.1.2
    have hd : s.check (i.val-(j.val+1)) c.earlier = true := by
      rw [← Nat.sub_sub];exact ho.1.2
    have hl := s.checked ha
    have hm := s.checked hb
    have hn' := s.checked ho.1.1.2
    have hp := s.checked hd
    simp only [lag,if_pos hij]
    change (c.lo:ℝ) ≤ _ ∧ _ ≤ (c.hi:ℝ)
    rw [Entry.hi,Entry.lo,Nat.cast_add,Nat.cast_sub ho.2]
    push_cast
    constructor <;> linarith only [hl,hm,hn',hp]
  · rw [vanished s (i.val+1) j.val (by omega),vanished s (i.val+1) (j.val+1) (by omega),
      vanished s i.val j.val (by omega),vanished s i.val (j.val+1) (by omega)]
    simp [lag,hij]
end Impact.Lag
