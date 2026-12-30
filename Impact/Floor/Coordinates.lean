import Impact.Floor.Trial
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
namespace Box
abbrev Arm := ℝ × ℝ
abbrev CellData := Arm × Arm
abbrev Chart (n : ℕ) := Fin n → CellData
variable {n : ℕ} {h : ℝ}

def coord (z : Side) : Arm :=
  let u := Real.sqrt (Real.sqrt z.d)
  (u,u*z.z)
def enc (w : Fin n → Mix) : Chart n := fun i => (coord (w i).buy,coord (w i).sell)

def amt (x : Arm) := x.1^2 * x.2^2
def rt (x : Arm) := x.1^3 * x.2
def bill (x : Arm) := x.2^4
def used (b : CellData) := b.1.1^4 + b.2.1^4

theorem coord_d (z : Side) : (coord z).1^4 = z.d := by
  change (Real.sqrt (Real.sqrt z.d))^4 = z.d
  rw [show (4:ℕ)=2*2 by decide,pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt z.dn]

theorem coord_p (z : Side) : amt (coord z) = z.p := by
  have h : (coord z).2=(coord z).1*z.z := rfl
  rw [amt,h,Side.p]
  linear_combination z.z^2 * coord_d z

theorem coord_q (z : Side) : rt (coord z) = z.q := by
  have h : (coord z).2=(coord z).1*z.z := rfl
  rw [rt,h,Side.q]
  linear_combination z.z * coord_d z

theorem coord_e (z : Side) : bill (coord z) = z.e := by
  have h : (coord z).2=(coord z).1*z.z := rfl
  rw [bill,h,mul_pow,coord_d,Side.e]

theorem coord_range (z : Side) (hd : z.d ≤ 1) (he : z.e ≤ n) :
    0 ≤ coord z ∧ coord z ≤ ((n:ℝ)+1,(n:ℝ)+1) := by
  have h0 : 0 ≤ (coord z).1 := Real.sqrt_nonneg _
  have h1 : 0 ≤ (coord z).2 := mul_nonneg h0 z.zn
  have hx : (1:ℝ) ≤ n+1 := by have := Nat.cast_nonneg (α:=ℝ) n;linarith
  have hy := one_le_pow₀ hx (n:=4)
  refine ⟨⟨h0,h1⟩,⟨?_,?_⟩⟩
  · apply (pow_le_pow_iff_left₀ h0 (by positivity : (0:ℝ) ≤ n+1) (by decide : 4 ≠ 0)).mp
    rw [coord_d]
    exact hd.trans hy
  · apply (pow_le_pow_iff_left₀ h1 (by positivity : (0:ℝ) ≤ n+1) (by decide : 4 ≠ 0)).mp
    change bill (coord z) ≤ ((n:ℝ)+1)^4
    rw [coord_e]
    exact he.trans ((by linarith : (n:ℝ) ≤ n+1).trans (le_self_pow₀ hx (by decide)))

def decode (x : Arm) (hx : 0 ≤ x) : Side :=
  ⟨x.1^4,x.2/x.1,by positivity,div_nonneg hx.2 hx.1⟩

theorem decode_p (x : Arm) (hx : 0 ≤ x) : (decode x hx).p=amt x := by
  unfold Side.p decode amt; dsimp only
  by_cases hu : x.1 = 0
  · simp [hu]
  field_simp

theorem decode_q (x : Arm) (hx : 0 ≤ x) : (decode x hx).q=rt x := by
  unfold Side.q decode rt; dsimp only
  by_cases hu : x.1 = 0
  · simp [hu]
  field_simp

theorem decode_e (x : Arm) (hx : 0 ≤ x) : (decode x hx).e ≤ bill x := by
  unfold Side.e decode bill; dsimp only
  by_cases hu : x.1 = 0
  · simp [hu,show (0:ℝ) ≤ x.2^4 from by positivity]
  apply le_of_eq
  field_simp

end Box

end Impact.Floor
