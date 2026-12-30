import Impact.Model
/-!
All fractional powers of a possibly signed signal are built from the real
cube root. The two auxiliary homogeneities are 5/3 and 4/3.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def eps : ℝ := 36 / 1000
def gamma : ℝ := 5 / 4
def d : ℝ := 2529565 / 100000

theorem odd_surj {n : ℕ} (hn : Odd n) : Function.Surjective (fun x : ℝ => x^n) := by
  intro x
  have hnz : n ≠ 0 := by obtain ⟨k,hk⟩ := hn;omega
  rcases le_total 0 x with h|h
  · exact ⟨_,Real.rpow_inv_natCast_pow h hnz⟩
  · refine ⟨-((-x) ^ ((n:ℝ)⁻¹)),?_⟩
    dsimp only
    rw [hn.neg_pow, Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) hnz,neg_neg]

def thirdIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x => x^3)
    ((by decide : Odd 3).strictMono_pow) (odd_surj (by decide))

def third (t : ℝ) := thirdIso.symm t

@[fun_prop] theorem third_cont : Continuous third := thirdIso.symm.continuous

theorem third_pow (x : ℝ) : (third x)^3 = x := thirdIso.apply_symm_apply x
theorem pow_third (x : ℝ) : third (x^3) = x := thirdIso.symm_apply_apply x

theorem third_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ third x := by
  rw [← (by decide : Odd 3).pow_nonneg_iff,third_pow]
  exact h

theorem third_np {x : ℝ} (h : x ≤ 0) : third x ≤ 0 := by
  rw [← (by decide : Odd 3).pow_nonpos_iff,third_pow]
  exact h

theorem third_pos {x : ℝ} (h : 0 < x) : 0 < third x :=
  lt_of_le_of_ne (third_nn h.le) (by
    intro e
    have hv := third_pow x
    rw [← e] at hv
    norm_num at hv
    exact h.ne hv)

theorem third_bound {x M : ℝ} (h : |x| ≤ M) : |third x| ≤ third M := by
  apply ((by decide : Odd 3).strictMono_pow).le_iff_le.mp
  dsimp only
  rw [←abs_pow, third_pow, third_pow]
  exact h

def moment (t : ℝ) := (third t)^8
def phi (t : ℝ) := (third t)^5

@[fun_prop] theorem moment_cont : Continuous moment := third_cont.pow 8
@[fun_prop] theorem phi_cont : Continuous phi := third_cont.pow 5

theorem moment_nn (t : ℝ) : 0 ≤ moment t := by
  unfold moment
  exact Even.pow_nonneg (by decide : Even 8) _

theorem phi_mul (t : ℝ) : phi t*t = moment t := by
  unfold phi moment
  rw [show 8 = 5+3 from rfl,pow_add,third_pow]

def eta (x : ℝ) := x^3 * |x|

@[fun_prop] theorem eta_cont : Continuous eta := by unfold eta;fun_prop

theorem eta_pos {x : ℝ} (h : 0 ≤ x) : eta x = x^4 := by
  rw [eta,abs_of_nonneg h]; ring

theorem eta_neg {x : ℝ} (h : x ≤ 0) : eta x = -x^4 := by
  rw [eta,abs_of_nonpos h]; ring

theorem eta_sq (x : ℝ) : (eta x)^2 = x^8 := by
  rw [eta,mul_pow,sq_abs]; ring

theorem eta_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : eta (x*y) = x^4 * eta y := by
  rw [eta,eta,abs_mul,abs_of_nonneg hx];ring

theorem eta_surj : Function.Surjective eta := by
  have get (x : ℝ) (h : 0 ≤ x) : ∃ v : ℝ, 0 ≤ v ∧ v^4 = x :=
    ⟨x^((4:ℕ):ℝ)⁻¹,Real.rpow_nonneg h _, Real.rpow_inv_natCast_pow h (by decide)⟩
  intro x
  rcases le_total 0 x with h|h
  · obtain ⟨v,hv,rfl⟩ := get x h
    exact ⟨v,eta_pos hv⟩
  · obtain ⟨v,hv,he⟩ := get (-x) (neg_nonneg.mpr h)
    refine ⟨-v,?_⟩
    rw [eta_neg (neg_nonpos.mpr hv),show (-v)^4 = v^4 by ring,he,neg_neg]

end Impact.Gap
