import Impact.Gap.Boxes
/-! A family of quadratic estimates on directed edges.
The direction is essential for the two different powers 3 and 5. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Cone
open Impact.Gap

def westFee (t : ℝ) : ℝ := (4375000 - 1845435/t^3)/2529565
def eastFee (t : ℝ) : ℝ := (2625000 - 95435*t^5)/2529565
def fee (t u v : ℝ) := westFee t * u^2 + eastFee t * v^2 - 2*t*u*v

def defect (x y : ℝ) := (105:ℝ)/4*(eta y)^2 - 70*x^5*y^3 + 175/4*(eta x)^2

theorem defect_nn (x y : ℝ) : 0 ≤ defect x y :=
  le_trans (mul_nonneg (by norm_num [d] : 0 ≤ d) (sq_nonneg _)) (excess x y)

theorem tilted {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    d*fee t (eta x) (eta y) ≤ defect x y := by
  have he := excess x (t*y)
  rw [eta_mul ht.le] at he
  apply le_of_mul_le_mul_left _ (pow_pos ht 3)
  have hc : t^3*(defect x y-d*fee t (eta x) (eta y)) =
      (105/4*(t^4*eta y)^2 - 70*x^5*(t*y)^3 + 175/4*(eta x)^2)
        - d*(eta x-t^4*eta y)^2 := by
    unfold defect d fee westFee eastFee
    field_simp
    ring
  rw [mul_sub] at hc
  linarith only [he,hc]

variable {p Y x : ℝ → ℝ}

theorem full_rem (s : Signal p Y x) {t u : ℝ} (ht : t ∈ unit.closed)
    (hu : u ∈ unit.closed) :
    q p t * leftP p u * defect (x t) (x u) = rem p Y x (t,u) := by
  unfold rem
  dsimp only
  rw [s.center_eq _ ht,s.norm _ hu]
  simp only [defect,mL,mR,w,q,leftP]
  ring

def spread (a b x : ℝ → ℝ) (t : ℝ) (r : ℝ × ℝ) :=
  a r.1 * b r.2 * fee t (w x r.1) (w x r.2)

theorem spread_int {a b : ℝ → ℝ} (t : ℝ) (hx : Continuous x)
    (ha : IntegrableOn a unit.dom) (hb : IntegrableOn b unit.dom) :
    Integrable (spread a b x t) (rect unit unit) :=
  rect_mul unit unit (ha.mul_prod hb)
    (H:=fun r => fee t (w x r.1) (w x r.2)) (by unfold fee;fun_prop)

theorem spread_eq {a b : ℝ → ℝ} (t : ℝ) (hx : Continuous x)
    (ha : IntegrableOn a unit.dom) (hb : IntegrableOn b unit.dom) :
    (∫ r, spread a b x t r ∂rect unit unit) =
      westFee t * (V a x * R b) + eastFee t * (R a * V b x) - (2*t) * (U a x * U b x) := by
  let Y := fun (g : ℝ → ℝ) t => g t * w x t
  let Z := fun (g : ℝ → ℝ) t => g t * (w x t)^2
  have ic := (Strict.mul_on _ ha ((w_cont hx).pow 2)).mul_prod hb
  have ie := ha.mul_prod (Strict.mul_on _ hb ((w_cont hx).pow 2))
  have iu := (Strict.mul_on _ ha (w_cont hx)).mul_prod (Strict.mul_on _ hb (w_cont hx))
  have e0 : spread a b x t = fun r : ℝ × ℝ =>
      westFee t * (Z a r.1 * b r.2) + eastFee t * (a r.1 * Z b r.2)
        - 2*t*(Y a r.1 * Y b r.2) := by
    ext r
    dsimp only [Y,Z,spread,fee]
    ring
  rw [e0]
  refine (integral_sub ((ic.const_mul (westFee t)).add (ie.const_mul (eastFee t)))
    (iu.const_mul (2*t))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (ic.const_mul _) (ie.const_mul _)]
  simp only [integral_const_mul]
  unfold V R U Cell.mass
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (congrArg (fun z => westFee t*z) (integral_prod_mul (Z a) b))
      (congrArg (fun z => eastFee t*z) (integral_prod_mul a (Z b))))
    (congrArg (fun z => 2*t*z) (integral_prod_mul (Y a) (Y b)))

end Impact.Cone
