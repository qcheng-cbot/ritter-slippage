import Impact.Whole.Grid
import Impact.Choice.Ledger
import Impact.Finite.Bilinear
/-! Extension to bounded measurable signals. The two fields are
averaged separately, with exactly the same partition. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Choice
variable {ι : Type} [Fintype ι] {u v : ℝ → ℝ} {x y : ι → ℝ}
    {c : Cell} {X h : ℝ}

theorem squaring (hu : Nice u) (hc : c.dom ⊆ unit.dom) (he : c.mass u = c.len*X) :
    c.len*X^2 ≤ c.mass (fun t => u t^2) := by
  have hi : IntegrableOn u c.dom := hu.choose_spec.ig.mono_set hc
  have hj := (hu.choose_spec.power 2).ig.mono_set hc
  have h1 := (hi.const_mul (2*X)).sub (c.intg (f:=fun _ => X^2) continuous_const)
  have h2 : c.mass (fun t => 2*X*u t-X^2) ≤ c.mass (fun t => u t^2) :=
    setIntegral_mono_on h1 hj c.meas (fun t _ => by linarith only [sq_nonneg (u t-X)])
  have hk : c.mass (fun t => 2*X*u t-X^2) = c.mass (fun t => 2*X*u t) - c.mass (fun _ => X^2) :=
    integral_sub (hi.const_mul _) (c.intg continuous_const)
  rw [hk,c.mass_mul,c.mass_const,he] at h2
  linarith only [h2]

theorem means (p : Grid ι) (hu : Nice u) (hx : ∀ i, (p.cell i).mass u = (p.cell i).len*x i) :
    ∑ i, (p.cell i).len*x i^2 ≤ unit.mass (fun t => u t^2) :=
  le_trans (Finset.sum_le_sum fun i _ => squaring hu (p.inside i) (hx i))
    (p.sum_mass _ (hu.power 2).ig).le

theorem differences (p : Grid ι) (hu : Nice u) (hv : Nice v)
    (hx : ∀ i, (p.cell i).mass u = (p.cell i).len*x i)
    (hy : ∀ i, (p.cell i).mass v = (p.cell i).len*y i) :
    ∑ i, (p.cell i).len*(x i-y i)^2 ≤ unit.mass (fun t => (u t-v t)^2) := by
  apply means p (hu.sub hv) (x:=fun i => x i-y i)
  intro i
  rw [mul_sub,←hx,←hy]
  exact integral_sub (hu.choose_spec.ig.mono_set (p.inside i)) (hv.choose_spec.ig.mono_set (p.inside i))

theorem projected (p : Grid ι) (hu : Nice u) (hv : Nice v) (hp : p.Mesh h) :
    0 ≤ unit.mass (fun t => (u t-v t)^2) + 2*form unit unit u v +
      (2*hu.choose*hv.choose + Strict.energy u + Strict.energy v)*F (2*h) := by
  let avg (w : ℝ → ℝ) (i : ι) := (p.cell i).mass w / (p.cell i).len
  have eq (w : ℝ → ℝ) (i : ι) : (p.cell i).mass w = (p.cell i).len*avg w i :=
    (mul_div_cancel₀ _ (p.cell i).pos.ne').symm
  have hd := differences p hu hv (eq u) (eq v)
  have ht := step_test p (avg u) (avg v)
  have hm := p.err_mat hp _ _ (eq u) (eq v)
  have hc := mul_le_mul_of_nonneg_left (add_le_add (means p hu (eq u)) (means p hv (eq v))) (F_nn (2*h))
  have he := Relax.Field.error p hp hu.choose_spec hv.choose_spec
  unfold Strict.energy
  linarith only [ht,hd,(abs_le.mp he).1,mul_le_mul_of_nonneg_left
    (le_abs_self (p.mat (avg u) (avg v)-p.small u v)) (by norm_num : (0:ℝ) ≤ 2),hm,hc]

theorem contract (hu : Nice u) (hv : Nice v) :
    0 ≤ unit.mass (fun t => (u t-v t)^2) + 2*form unit unit u v := by
  let C := 2*hu.choose*hv.choose + Strict.energy u + Strict.energy v
  let L := unit.mass (fun t => (u t-v t)^2) + 2*form unit unit u v
  have hh : Tendsto (fun n => L + C*F (2*step n)) atTop (𝓝 L) := by
    simpa using (F_lim.const_mul C).const_add L
  apply ge_of_tendsto' hh
  intro n
  exact projected (equal (n+1) n.succ_pos) hu hv (by simpa [step] using equal_mesh n.succ_pos)

end Impact.Whole

