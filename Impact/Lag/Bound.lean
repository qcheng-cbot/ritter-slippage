import Impact.Lag.Kernel

noncomputable section
namespace Impact.Lag
open Cert
open Finset
variable (b : ℕ) (s : Scale) (L : List Entry) (hn : L.length = s.T)

def capacity := (mass (·.xp s) L + mass (·.xm s) L) *
  mass (fun c => c.zp s + c.zm s) L * mass Entry.hi L

def charge (x z w : Entry → ℕ) :=
  read b L.length (highFirst b x L) (lowFirst b z L) (lowFirst b w L)

theorem charge_eq (hc : capacity s L < 2^b) (x z w : Entry → ℕ)
    (hx : ∀ c, x c ≤ c.xp s+c.xm s)
    (hz : ∀ c, z c ≤ c.zp s+c.zm s)
    (hw : ∀ c, w c ≤ c.hi) :
    (charge b L x z w:ℝ) = ∑ i, ∑ j, (x (L.get i):ℝ) * z (L.get j) *
      lag (fun k => w (L.get k)) i j := by
  have h : (∑ i, x (L.get i)) * (∑ j, z (L.get j)) * (∑ k, w (L.get k)) < 2^b := by
    simp only [capacity,mass_sum] at hc
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) hc
    · rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => hx _
    · exact sum_le_sum fun j _ => hz _
    · exact sum_le_sum fun k _ => hw _
  rw [charge,high_sum,low_sum,low_sum,read_eq _ (fun i => x (L.get i))
    (fun j => z (L.get j)) (fun k => w (L.get k)) h]
  push_cast
  rfl

theorem pair (hr : ready s L) (i j : Fin L.length) :
    (s.H:ℝ) * s.M^2 * s.R^3 *
      (W ((grid s L hn).cell i) ((grid s L hn).cell j) * (profile s L i).x * (profile s L j).z) ≤
    (((L.get i).xp s:ℝ)*(L.get j).zp s + (L.get i).xm s*(↑((L.get j).zm s):ℝ)) *
      lag (fun k => (L.get k).hi) i j -
    (((L.get i).xp s:ℝ)*(L.get j).zm s + (L.get i).xm s*(↑((L.get j).zp s):ℝ)) *
      lag (fun k => (L.get k).lo) i j := by
  obtain ⟨hl,hu⟩ := weight_interval s L hn hr i j
  have hp := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ ((L.get i).xp s:ℝ)*(L.get j).zp s + (L.get i).xm s*(↑((L.get j).zm s):ℝ) by positivity)
  have hm := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ ((L.get i).xp s:ℝ)*(L.get j).zm s + (L.get i).xm s*(↑((L.get j).zp s):ℝ) by positivity)
  refine le_trans (le_of_eq ?_) (sub_le_sub hp hm)
  have he : (s.M:ℝ)^2*s.R^3 * (profile s L i).x * (profile s L j).z =
      (L.get i).r.X s * (L.get j).r.Z s := by
    rw [← Rate.mix_X,← Rate.mix_Z,profile,profile];ring
  simp only [Entry.xp,Entry.xm,Entry.zp,Entry.zm]
  unfold Rate.X Rate.Z at he
  linear_combination (s.H:ℝ)*W ((grid s L hn).cell i) ((grid s L hn).cell j)*he

theorem exposure (hr : ready s L) (hc : capacity s L < 2^b) :
    (s.H:ℝ) * s.M^2 * s.R^3 * (grid s L hn).J (profile s L) ≤
      ((account b s 0 L).agree b:ℝ) - (account b s 0 L).cross b := by
  have hp (c : Entry) : c.xp s ≤ c.xp s + c.xm s := Nat.le_add_right _ _
  have hm (c : Entry) : c.xm s ≤ c.xp s + c.xm s := Nat.le_add_left _ _
  have hq (c : Entry) : c.zp s ≤ c.zp s + c.zm s := Nat.le_add_right _ _
  have hr' (c : Entry) : c.zm s ≤ c.zp s + c.zm s := Nat.le_add_left _ _
  have hw (c : Entry) : c.lo ≤ c.hi := Nat.le_add_right _ _
  let D := charge b L
  change _ ≤ ((D (·.xp s) (·.zp s) Entry.hi + D (·.xm s) (·.zm s) Entry.hi:ℕ):ℝ) -
    ((D (·.xp s) (·.zm s) Entry.lo + D (·.xm s) (·.zp s) Entry.lo:ℕ):ℝ)
  unfold D
  rw [Nat.cast_add,Nat.cast_add,charge_eq b s L hc _ _ Entry.hi hp hq (fun _ => le_rfl),
    charge_eq b s L hc _ _ Entry.hi hm hr' (fun _ => le_rfl),charge_eq b s L hc _ _ _ hp hr' hw,
    charge_eq b s L hc _ _ _ hm hq hw,Tiles.J,Tiles.mat]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  simpa only [add_mul] using pair s L hn hr i j
end Impact.Lag
