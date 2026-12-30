import Impact.Certificate
/-!
The primitive at a cut uses only the earlier endpoint differences.
Each rounded corner is checked once, then shared by its two neighbors.
The suffix at or beyond the cut contributes exactly zero.
-/

noncomputable section
namespace Impact.Fine
open Cert
structure Cut where
  t : ℕ
  a : ℕ
  b : ℕ
  e : ℕ

def field (s : Scale) (t : ℕ) (L : List Rate) :=
  (L.map (fun j => (s.corner t j.l - s.corner t j.r) * j.Z s)).sum

theorem zeroCorner (s : Scale) {t u : ℕ} (hu : t ≤ u) : s.corner t u = 0 := by
  have h : (t:ℝ) / s.T ≤ u / (s.T:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hu) s.Tpos.le
  unfold Scale.corner P posPow
  rw [max_eq_right (sub_nonpos.mpr h),Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
  ring

theorem zeroField (s : Scale) (t : ℕ) (L : List Rate) (u : ℕ)
    (h : Cert.sequence s u L = true) (hu : t ≤ u) : field s t L = 0 := by
  induction L generalizing u with
  | nil => simp [field]
  | cons j js ih =>
    simp only [Cert.sequence,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    have hj := hu.trans h.1.1.ge
    have hr := hj.trans h.1.2.le
    rw [field,List.map_cons,List.sum_cons,zeroCorner s hj,zeroCorner s hr,sub_self,zero_mul,zero_add]
    exact ih j.r h.2 hr

def Cut.value (c : Cut) : ℝ := c.a - (c.b:ℝ)

def Cut.finish (c : Cut) (a b e : ℕ) : Bool :=
  (c.a == a) && (c.b == b) && (c.e == e)

def flow (s : Scale) (c : Cut) : List Rate → List ℕ → ℕ → ℕ → ℕ → Bool
  | [],qs,a,b,e => qs.isEmpty && c.finish a b e
  | j::_,[],a,b,e => decide (c.t ≤ j.l) && c.finish a b e
  | j::js,q::qs,a,b,e =>
    s.check (c.t - j.l) q &&
      flow s c js qs (a + q*j.zp s + qs.headD 0*j.zm s)
        (b + q*j.zm s + qs.headD 0*j.zp s) (e + j.zp s + j.zm s)

def covers (s : Scale) (c : Cut) (t : ℕ) (qs : List ℕ) : Prop :=
    (qs.headD 0:ℝ) ≤ s.corner c.t t ∧ s.corner c.t t ≤ (qs.headD 0:ℝ)+1

theorem done (s : Scale) (c : Cut) (L : List Rate) (u a b e : ℕ)
    (hs : Cert.sequence s u L = true) (h : c.finish a b e = true) (ht : c.t ≤ u) :
    covers s c u [] ∧
      |(a:ℝ) - b + field s c.t L - c.value| ≤ (c.e:ℝ) - e := by
  simp only [Cut.finish,Bool.and_eq_true,beq_iff_eq] at h
  rw [zeroField s c.t L u hs ht,Cut.value,h.1.1,h.1.2,h.2]
  simp [covers,zeroCorner s ht]

theorem telescoping (z w p q l r : ℝ) (hp : p ≤ l) (hp' : l ≤ p+1)
    (hq : q ≤ r) (hq' : r ≤ q+1) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    |(l-r)*(z-w) - (p*z+q*w-p*w-q*z)| ≤ z+w := by
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hp hz,
    mul_le_mul_of_nonneg_right hp hw, mul_le_mul_of_nonneg_right hp' hz,
    mul_le_mul_of_nonneg_right hp' hw, mul_le_mul_of_nonneg_right hq hz,
    mul_le_mul_of_nonneg_right hq hw, mul_le_mul_of_nonneg_right hq' hz,
    mul_le_mul_of_nonneg_right hq' hw]

theorem flow_valid (s : Scale) (c : Cut) (L : List Rate) (u a b e : ℕ)
    (qs : List ℕ) (hs : Cert.sequence s u L = true) (ht : c.t ≤ s.T)
    (h : flow s c L qs a b e = true) :
    covers s c u qs ∧ |(a:ℝ) - b + field s c.t L - c.value| ≤ (c.e:ℝ) - e := by
  induction L generalizing u a b e qs with
  | nil =>
    cases qs with
    | nil =>
      have hu : u = s.T := by simpa [Cert.sequence] using hs
      exact done s c [] u a b e hs (by simpa [flow] using h) (ht.trans hu.ge)
    | cons k ks => simp [flow] at h
  | cons j js ih =>
    have hl := hs
    simp only [Cert.sequence,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
    cases qs with
    | nil =>
      simp only [flow,Bool.and_eq_true,decide_eq_true_eq] at h
      exact done s c (j::js) u a b e hl h.2 (h.1.trans hs.1.1.le)
    | cons q qs =>
      simp only [flow,Bool.and_eq_true] at h
      have he := s.checked h.1
      refine ⟨?_,?_⟩
      · rw [← hs.1.1]
        exact he
      obtain ⟨hu,hf⟩ := ih j.r _ _ _ qs hs.2 h.2
      have hb := telescoping (j.zp s) (j.zm s) _ _ _ _ he.1 he.2 hu.1 hu.2
        (by positivity) (by positivity)
      rw [field,List.map_cons,List.sum_cons,Rate.Z,abs_le]
      change |(_ : ℝ) - _ + field s c.t js - _| ≤ _ at hf
      rw [abs_le] at hf hb
      push_cast at hf
      unfold field at hf
      constructor <;> linarith only [hf.1,hf.2,hb.1,hb.2]

end Impact.Fine
