import Slippage.Series

/- 28  Impact.Bounds -/
section
/-!
Integer enclosures for entries of the exact impact matrix. All negative
differences are clipped at zero, just as in the definition of P.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Cert

structure Scale where
  T : ℕ
  R : ℕ
  M : ℕ
  H : ℕ
  ht : 0 < T
  hr : 0 < R
  hm : 0 < M
  hh : 0 < H

namespace Scale
variable (s : Scale)
theorem Tpos : (0:ℝ) < s.T := by exact_mod_cast s.ht
theorem Rpos : (0:ℝ) < s.R := by exact_mod_cast s.hr
theorem Mpos : (0:ℝ) < s.M := by exact_mod_cast s.hm
theorem Hpos : (0:ℝ) < s.H := by exact_mod_cast s.hh

def corner (a b : ℕ) := (s.H:ℝ) * P ((a:ℝ) / s.T - b / (s.T:ℝ))

theorem corner_nn (a b : ℕ) : 0 ≤ s.corner a b :=
  mul_nonneg s.Hpos.le (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_right _ _) _))

theorem corner_pow (a b : ℕ) :
    (21 * s.corner a b) ^ 4 * (s.T:ℝ) ^ 7 =
      (16 * (s.H:ℝ)) ^ 4 * ((↑(a-b) : ℝ)) ^ 7 := by
  have he : max ((a:ℝ) / s.T - b / (s.T:ℝ)) 0 = (↑(a-b):ℝ) / s.T := by
    rcases le_total b a with h|h
    · rw [Nat.cast_sub h,sub_div, max_eq_left (sub_nonneg.mpr
        (div_le_div_of_nonneg_right (by exact_mod_cast h) s.Tpos.le))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,zero_div, max_eq_right (sub_nonpos.mpr
        (div_le_div_of_nonneg_right (by exact_mod_cast h) s.Tpos.le))]
  have ht := s.Tpos
  unfold corner P posPow
  rw [he, mul_pow, mul_pow, mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (7/4:ℝ)*(↑(4:ℕ)) = ↑(7:ℕ) by norm_num, Real.rpow_natCast]
  field_simp

def check (d q : ℕ) : Bool := decide ((21*q)^4 * s.T^7 ≤ (16*s.H)^4 * d^7) &&
    decide ((16*s.H)^4 * d^7 ≤ (21*(q+1))^4 * s.T^7)

theorem checked {a b q : ℕ} (h : s.check (a-b) q = true) :
    (q:ℝ) ≤ s.corner a b ∧ s.corner a b ≤ (q:ℝ) + 1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl : (21*(q:ℝ))^4 * (s.T:ℝ)^7 ≤ (16*(s.H:ℝ))^4 * (↑(a-b):ℝ)^7 := by
    exact_mod_cast h.1
  have hu : (16*(s.H:ℝ))^4 * (↑(a-b):ℝ)^7 ≤ (21*((q:ℝ)+1))^4 * (s.T:ℝ)^7 := by
    exact_mod_cast h.2
  rw [← s.corner_pow] at hl hu
  have ht := pow_pos s.Tpos 7
  have hc := s.corner_nn a b
  constructor
  · by_contra! hh
    exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀
      (mul_lt_mul_of_pos_left hh (by norm_num : (0:ℝ) < 21)) (by positivity) (by decide : 4 ≠ 0)) ht).not_ge hl
  · by_contra! hh
    exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀
      (mul_lt_mul_of_pos_left hh (by norm_num : (0:ℝ) < 21)) (by positivity) (by decide : 4 ≠ 0)) ht).not_ge hu

end Scale

structure Rate where
  l : ℕ
  r : ℕ
  u : ℕ
  a : ℕ
  b : ℕ
  plus : ℕ
  minus : ℕ

def weight (s : Scale) (i j : Rate) := s.corner i.r j.l - s.corner i.r j.r -
    s.corner i.l j.l + s.corner i.l j.r

structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Box

def ok (q : Box) (s : Scale) (i j : Rate) : Bool :=
    s.check (i.r-j.l) q.a && s.check (i.r-j.r) q.b &&
    s.check (i.l-j.l) q.c && s.check (i.l-j.r) q.d

theorem limits {q : Box} {s : Scale} {i j : Rate} (h : q.ok s i j = true) :
    (q.a:ℝ) + q.d - (q.b + (q.c:ℝ) + 2) ≤ weight s i j ∧
    weight s i j ≤ (q.a:ℝ) + q.d + 2 - (q.b + (q.c:ℝ)) := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨ha,ha'⟩ := s.checked h.1.1.1
  obtain ⟨hb,hb'⟩ := s.checked h.1.1.2
  obtain ⟨hc,hc'⟩ := s.checked h.1.2
  obtain ⟨hd,hd'⟩ := s.checked h.2
  unfold weight
  constructor <;> linarith

end Box
end Cert
end Impact
end
end

/- 29  Impact.Checker -/
section
/-!
The verification algorithm uses natural numbers throughout.
The root witnesses and both claimed row totals are untrusted.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Cert
namespace Rate
variable (i : Rate) (s : Scale)

def f := min i.u s.M
def g := s.M - i.f s
def xp := i.f s * i.a^2
def xm := i.g s * i.b^2
def zp := i.f s * i.a
def zm := i.g s * i.b
def cost := i.f s * i.a^4 + i.g s * i.b^4 + s.R^2 * (i.xp s + i.xm s)
def dur := i.r - i.l
def pos := i.dur * i.xp s
def neg := i.dur * i.xm s
def total := i.dur * i.cost s

def X := (i.xp s : ℝ) - i.xm s
def Z := (i.zp s : ℝ) - i.zm s

def mix : Mix where
  buy := ⟨(i.f s:ℝ)/s.M,(i.a:ℝ)/s.R,by positivity,by positivity⟩
  sell := ⟨(i.g s:ℝ)/s.M,(i.b:ℝ)/s.R,by positivity,by positivity⟩
  space := by
    dsimp only
    rw [← add_div,div_le_iff₀ s.Mpos,one_mul]
    exact_mod_cast le_of_eq (Nat.add_sub_of_le (min_le_right i.u s.M))

theorem mix_X : (s.M:ℝ) * s.R^2 * (i.mix s).x = i.X s := by
  have hm := s.Mpos
  have hr := s.Rpos
  simp only [mix,Mix.x,Side.p,X,xp,xm]
  push_cast
  field_simp

theorem mix_Z : (s.M:ℝ) * s.R * (i.mix s).z = i.Z s := by
  have hm := s.Mpos
  have hr := s.Rpos
  simp only [mix,Mix.z,Side.q,Z,zp,zm]
  push_cast
  field_simp

theorem mix_cost : (s.M:ℝ) * s.R^4 * (i.mix s).cost = i.cost s := by
  have hm := s.Mpos
  have hr := s.Rpos
  simp only [mix,Mix.cost,Mix.a,Mix.b,Side.e,Side.p,cost,xp,xm]
  push_cast
  field_simp
end Rate

def same (s : Scale) (i j : Rate) := i.xp s * j.zp s + i.xm s * j.zm s
def opp (s : Scale) (i j : Rate) := i.xp s * j.zm s + i.xm s * j.zp s
def high (s : Scale) (i j : Rate) (q : Box) :=
    (q.a+q.d+2) * same s i j + (q.b+q.c+2) * opp s i j
def low (s : Scale) (i j : Rate) (q : Box) :=
    (q.b+q.c) * same s i j + (q.a+q.d) * opp s i j
def charge (s : Scale) (i j : Rate) := weight s i j * i.X s * j.Z s

theorem pair_valid {s : Scale} {i j : Rate} {q : Box} (h : q.ok s i j = true) :
    charge s i j ≤ (high s i j q:ℝ) - low s i j q := by
  have he : i.X s * j.Z s = (same s i j:ℝ) - opp s i j := by
    simp only [Rate.X, Rate.Z,same,opp]
    push_cast
    ring
  have hu := mul_le_mul_of_nonneg_right (Box.limits h).2 (Nat.cast_nonneg (same s i j))
  have hl := mul_le_mul_of_nonneg_right (Box.limits h).1 (Nat.cast_nonneg (opp s i j))
  rw [charge,mul_assoc,he,high,low]
  push_cast
  linarith only [hu,hl]

def dot (s : Scale) (i : Rate) : List Rate → List Box → ℕ → ℕ → Bool
  | [], _, a, b => decide (i.minus + a ≤ i.plus + b)
  | _::_, [], _, _ => false
  | j::js, q::qs, a,b => q.ok s i j &&
      dot s i js qs (a + high s i j q) (b + low s i j q)

theorem dot_valid (s : Scale) (i : Rate) (L : List Rate) (qs : List Box) (a b : ℕ)
    (h : dot s i L qs a b = true) :
    (L.map (charge s i)).sum + (a:ℝ) - b ≤ (i.plus:ℝ) - i.minus := by
  induction L generalizing qs a b with
  | nil =>
    simp only [dot,decide_eq_true_eq] at h
    simp only [List.map_nil,List.sum_nil]
    have he : (i.minus:ℝ) + a ≤ i.plus + (b:ℝ) := by exact_mod_cast h
    linarith
  | cons j js ih =>
    cases qs with
    | nil => simp [dot] at h
    | cons q qs =>
      simp only [dot,Bool.and_eq_true] at h
      have hh := ih _ _ _ h.2
      push_cast at hh
      rw [List.map_cons,List.sum_cons]
      linarith only [hh,pair_valid h.1]

def rows (s : Scale) (L : List Rate) : List Rate → List (List Box) → Bool
  | [], _ => true
  | _::_, [] => false
  | i::is, q::qs => dot s i L q 0 0 && rows s L is qs

theorem rows_valid (s : Scale) (L I : List Rate) (qs : List (List Box))
    (h : rows s L I qs = true) (i : Rate) (hi : i ∈ I) :
    (L.map (charge s i)).sum ≤ (i.plus:ℝ) - i.minus := by
  induction I generalizing qs with
  | nil => simp at hi
  | cons j js ih =>
    cases qs with
    | nil => simp [rows] at h
    | cons q qs =>
      simp only [rows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hi with rfl|hm
      · simpa using dot_valid _ _ _ _ _ _ h.1
      · exact ih _ h.2 hm

def sequence (s : Scale) : ℕ → List Rate → Bool
  | t, [] => t == s.T
  | t, i::is => (i.l == t) && decide (i.l < i.r) && sequence s i.r is

def verify (s : Scale) (L : List Rate) (a b : ℕ) (qs : List (List Box)) : Bool :=
    sequence s 0 L && decide (0 < b) &&
    ((L.map (fun i => i.pos s)).sum == (L.map (fun i => i.neg s)).sum) &&
    decide (b * s.T * s.R * (L.map Rate.plus).sum +
      a * s.H * s.M * (L.map (fun i => i.total s)).sum < b * s.T * s.R * (L.map Rate.minus).sum)
      && rows s L L qs

end Cert
end Impact
end
end

/- 30  Impact.Certificate -/
section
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
end
end

/- 31  Impact.Illustration -/
section
/-!
A small lower bound from exactly three intervals. The first five fields
of each rate are the endpoints, buy share and two root speeds, in units
1/16, 1/5 and 1/4 respectively. The last two fields enclose row charges.
-/
namespace Impact.Illustration
open Cert

def sc : Scale := ⟨16, 4, 5, 100000000, by decide, by decide, by decide, by decide⟩

def rates : List Rate := [
  ⟨0, 1, 3, 1, 4, 86311260, 0⟩,
  ⟨1, 12, 0, 0, 1, 1136444225, 0⟩,
  ⟨12, 16, 1, 5, 1, 0, 2315905745⟩]

def boxes : List (List Box) := [
  [⟨595238,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩],
  [⟨46052997,39548308,595238,0⟩, ⟨39548308,0,0,0⟩, ⟨0,0,0,0⟩],
  [⟨76190476,68053493,46052997,39548308⟩, ⟨68053493,6734350,39548308,0⟩, ⟨6734350,0,0,0⟩]]

theorem checked : verify sc rates 2192 100000 boxes = true := by decide +kernel

theorem lower : (2192:ℝ) / 100000 < threshold :=
  verify_sound sc rates 2192 100000 boxes checked

end Impact.Illustration
end

