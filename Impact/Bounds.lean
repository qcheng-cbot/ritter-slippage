import Impact.Kernel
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
