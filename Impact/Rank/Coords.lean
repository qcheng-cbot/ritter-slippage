import Impact.Rank.Local
import Impact.Gap.Mass

/-! A fourth-root chart for a single panel, chosen independently of
the linear interpolation weights in calendar time. -/
noncomputable section
open Set
namespace Impact.Rank
open Gap Gap.Panels Packed

def span (l r : ℕ) : ℝ := (r:ℝ)^4-(l:ℝ)^4
def west (l r : ℕ) (t : ℝ) := (time r-t)/(time r-time l)
def east (l r : ℕ) (t : ℝ) := (t-time l)/(time r-time l)
def arc (l r : ℕ) (t a b : ℝ) := Rank.blend (west l r t) (east l r t) a b

structure Window (l r : ℕ) (t : ℝ) : Prop where
  ord : l < r
  start : time l < t
  stop : t ≤ time r
  endpt : r ≤ T

namespace Window
variable {l r : ℕ} {t : ℝ} (w : Window l r t)
include w
theorem lt : time l < time r := time_lt w.ord
theorem pos : 0 < t := lt_of_le_of_lt (show 0 ≤ time l by unfold time;positivity) w.start
theorem inside : t ∈ unit.closed := by
  have h : time r ≤ time T := by
    rcases w.endpt.eq_or_lt with h|h
    · rw [h]
    exact (time_lt h).le
  rw [time_ends.2] at h
  exact ⟨w.pos.le,w.stop.trans h⟩
theorem span_pos : 0 < span l r := sub_pos.mpr
  (pow_lt_pow_left₀ (by exact_mod_cast w.ord) (Nat.cast_nonneg l) (by decide))
theorem na : 0 ≤ west l r t :=
  div_nonneg (sub_nonneg.mpr w.stop) (sub_nonneg.mpr w.lt.le)
theorem nb : 0 ≤ east l r t :=
  div_nonneg (sub_nonneg.mpr w.start.le) (sub_nonneg.mpr w.lt.le)
theorem unity : west l r t + east l r t = 1 := by
  rw [west,east,←add_div,sub_add_sub_cancel,div_self (sub_pos.mpr w.lt).ne']

theorem arc_eq (a b : ℝ) : span l r * arc l r t a b =
    (a*(r:ℝ)^4-b*(l:ℝ)^4)+(b-a)*((T:ℝ)^4*t) := by
  have he (j : ℕ) : (j:ℝ)^4 = (T:ℝ)^4*time j := by
    have hs := time_scaled j
    simpa [S,Nat.cast_pow] using hs.symm
  unfold span arc Rank.blend west east
  rw [he l,he r]
  have hw := sub_pos.mpr w.lt
  field_simp
  ring

theorem root : ∃ x : ℝ, 0 < x ∧ x^4=t ∧ ell t*x^3=1 := by
  let x := t ^ (1/4:ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos w.pos _
  have he : x^4=t := by
    unfold x
    rw [←Real.rpow_mul_natCast w.pos.le]
    norm_num
  refine ⟨x,hx,he,?_⟩
  unfold x ell
  rw [←Real.rpow_mul_natCast w.pos.le,←Real.rpow_add w.pos]
  norm_num

theorem range {x : ℝ} (hx : 0 < x) (he : x^4=t) :
    l ≤ (T:ℝ)*x ∧ (T:ℝ)*x ≤ r := by
  have ht := Tpos
  have h1 := w.start
  have h2 := w.stop
  rw [time,←he] at h1 h2
  constructor
  · rw [mul_comm,←div_le_iff₀ ht]
    exact (lt_of_pow_lt_pow_left₀ 4 hx.le h1).le
  rw [mul_comm,←le_div_iff₀ ht]
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h2
end Window

def both (k : ℕ) := (X k).add Y

theorem coordinates {l r : ℕ} (k : ℕ) {x : ℝ} (hlr : l < r)
    (hl : l ≤ x) (hr : x ≤ r) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ Holds k u v 1 (both k) 1 ∧
      Holds k u v 1 (affine k l r) x := by
  have hp : (l:ℝ)<r := by exact_mod_cast hlr
  let u := (x-l)/(r-l)
  let v := (r-x)/(r-l)
  have hh := sub_pos.mpr hp
  have he : u+v = 1 := by unfold u v;field_simp;ring
  have hf : r*u+l*v = x := by unfold u v;field_simp;ring
  refine ⟨u,v,div_nonneg (sub_nonneg.mpr hl) hh.le,div_nonneg (sub_nonneg.mpr hr) hh.le,?_,?_⟩
  · rw [←he]
    exact (Holds.left k u v).add (Holds.right k u v)
  have hj := affine_ok k l r u v
  rwa [hf] at hj

def span3 (l r : ℕ) : ℝ := (r:ℝ)^3-(l:ℝ)^3
def leftW (l r : ℕ) (t : ℝ) := ((r:ℝ)^3-cubeScale*pow34 t)/span3 l r
def rightW (l r : ℕ) (t : ℝ) := (cubeScale*pow34 t-(l:ℝ)^3)/span3 l r
def lineW (l r : ℕ) (t a b : ℝ) := blend (leftW l r t) (rightW l r t) a b

theorem cube_eq : (cubeScale:ℝ) = (T:ℝ)^3 := by norm_num [T,cubeScale]
theorem span3_pos {l r : ℕ} (h : l < r) : 0 < span3 l r :=
  sub_pos.mpr (pow_lt_pow_left₀ (by exact_mod_cast h) (Nat.cast_nonneg l) (by decide))

namespace Window
variable {l r : ℕ} {t : ℝ} (h : Window l r t)
include h

theorem point3 :
    (l:ℝ)^3 ≤ cubeScale*pow34 t ∧ (cubeScale:ℝ)*pow34 t ≤ (r:ℝ)^3 := by
  obtain ⟨hl,hr⟩ := h.range (Real.rpow_pos_of_pos h.pos _ : 0 < fourth t) (root4 h.pos.le)
  rw [cube_eq,←root3 h.pos.le,←mul_pow]
  exact ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) hl _,pow_le_pow_left₀
    ((Nat.cast_nonneg _).trans hl) hr _⟩

theorem left_nn : 0 ≤ leftW l r t :=
  div_nonneg (sub_nonneg.mpr h.point3.2) (span3_pos h.ord).le

theorem right_nn : 0 ≤ rightW l r t :=
  div_nonneg (sub_nonneg.mpr h.point3.1) (span3_pos h.ord).le

theorem sumW : leftW l r t + rightW l r t = 1 := by
  rw [leftW,rightW,←add_div,sub_add_sub_cancel,←show span3 l r = (r:ℝ)^3-(l:ℝ)^3 from rfl,
    div_self (span3_pos h.ord).ne']

theorem lineW_eq (a b : ℝ) : span3 l r * lineW l r t a b =
    (a*(r:ℝ)^3-b*(l:ℝ)^3)+(b-a)*((cubeScale:ℝ)*pow34 t) := by
  have hw := span3_pos h.ord
  unfold lineW blend leftW rightW
  field_simp
  ring

theorem scaled : blend (leftW l r t) (rightW l r t)
    ((l:ℝ)^3) ((r:ℝ)^3) = cubeScale*pow34 t := by
  apply mul_left_cancel₀ (span3_pos h.ord).ne'
  rw [show blend _ _ _ _ = lineW l r t ((l:ℝ)^3) ((r:ℝ)^3) from rfl,h.lineW_eq]
  unfold span3
  ring

end Window
end Impact.Rank
