import Impact.Mesh.Cut
/-! Connect the lattice bill to the exact relaxed optimum. The clipped
table has the same means as the schedule and no larger fees. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Mesh
open Phase Relax
variable {m : ℝ → Mix} {ι : Type} [Fintype ι] {c : Cell} {x z : ℝ → ℝ} {h : ℝ}

def read (p : Tiles c ι) (x : ℝ → ℝ) (i : ι) := mean (p.cell i) x
def record (p : Grid ι) (x z : ℝ → ℝ) := p.mat (read p x) (read p z)

theorem read_mass (p : Tiles c ι) (x : ℝ → ℝ) (i : ι) :
    (p.cell i).len * read p x i = (p.cell i).mass x := by
  rw [read,mean,mul_div_cancel₀ _ (p.cell i).pos.ne']

theorem read_bound (p : Tiles c ι) (hx : Field 1200 x) (i : ι) : |read p x i| ≤ 1200 := by
  have hi := field_mass hx (p.cell i).lt.le
  rw [←Choice.Nice.stock_delta ⟨_,hx⟩ (p.cell i).lt.le] at hi
  rw [read,mean,abs_div,abs_of_pos (p.cell i).pos,div_le_iff₀ (p.cell i).pos]
  exact hi

theorem Best.expense (hm : Best m) : A m+B m ≤ 2400 := by
  have hh : B m ≤ unit.mass (fun _ => 1200) := by
    apply setIntegral_mono_on hm.sched.b.ig (unit.intg continuous_const) unit.meas
    intro t _
    exact ((le_abs_self _).trans (hm.sched.b.bound t)).trans (by norm_num)
  rw [Cell.mass_const,unit_len] at hh
  linarith only [hh,hm.norm]

theorem recorded (p : Grid ι) (w : ι → Mix)
    (hx : ∀ i, (p.cell i).mass (X m) = (p.cell i).len*(w i).x)
    (hz : ∀ i, (p.cell i).mass (Z m) = (p.cell i).len*(w i).z) :
    p.J w = record p (X m) (Z m) := by
  have h1 : (fun i => (w i).x) = read p (X m) := by
    funext i
    exact mul_left_cancel₀ (p.cell i).pos.ne' ((hx i).symm.trans (read_mass _ _ _).symm)
  have h2 : (fun i => (w i).z) = read p (Z m) := by
    funext i
    exact mul_left_cancel₀ (p.cell i).pos.ne' ((hz i).symm.trans (read_mass _ _ _).symm)
  rw [Tiles.J,record,h1,h2]

theorem Best.compress (hm : Best m) (p : Grid ι) :
    ∃ w : ι → Mix, p.Balanced w ∧ p.A w ≤ A m ∧ p.B w = B m ∧
      p.J w = record p (X m) (Z m) := by
  obtain ⟨w,hw,ha,hb,hx,hz⟩ := hm.sched.average p
  exact ⟨w,hw,ha,hb,recorded p w hx hz⟩

theorem Best.below (hm : Best m) (p : Grid ι) : I m ≤ record p (X m) (Z m) := by
  obtain ⟨w,hw,ha,hb,hj⟩ := hm.compress p
  have hh := threshold_safe.table p w hw
  rw [Tiles.D_eq,hb,hj] at hh
  linarith only [hm.zero,hh,mul_le_mul_of_nonneg_left ha threshold_nn]

theorem F_pair (h : ℝ) : F (2*h) ≤ 3*rad h := by
  have he : max (2*h) 0 ≤ |2*h| := max_le (le_abs_self _) (abs_nonneg _)
  have hg : posPow (3/4) (2*h) ≤ rad (2*h) :=
    Real.rpow_le_rpow (le_max_right _ _) he (by norm_num)
  rw [rad_mul] at hg
  have hu : rad 2 ≤ 12/7 := by have hx := rho_bounds.2;unfold ρ at hx;linarith
  unfold F
  linarith only [hg,mul_le_mul_of_nonneg_right hu (rad_nn h),rad_nn h]

theorem Best.above (hm : Best m) (p : Grid ι) (hp : p.Mesh h) :
    record p (X m) (Z m) - I m ≤ scale*rad h := by
  obtain ⟨w,hw,ha,hb,hx,hz⟩ := hm.sched.average p
  have he := p.err_mat hp _ _ hx hz
  have hs : (∑ i, (p.cell i).len*(w i).x^2) ≤ A m :=
    (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (w i).x_sq (p.cell i).pos.le)).trans ha
  have ht : (∑ i, (p.cell i).len*(w i).z^2) ≤ B m :=
    (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (w i).z_sq
      (p.cell i).pos.le)).trans_eq hb
  have hh : 2 * |p.J w - p.small (X m) (Z m)| ≤ F (2*h)*2400 :=
    he.trans (mul_le_mul_of_nonneg_left ((add_le_add hs ht).trans hm.expense) (F_nn _))
  have hi : |I m - p.small (X m) (Z m)| ≤ 1200*1200*F (2*h) :=
    Field.error p hp hm.profile.left hm.profile.right
  rw [recorded p w hx hz] at hh
  unfold scale
  linarith only [hh,F_pair h,rad_nn h,(abs_le.mp hi).1,
    le_abs_self (record p (X m) (Z m)-p.small (X m) (Z m))]

end Impact.Mesh
