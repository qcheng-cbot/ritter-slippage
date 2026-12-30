import Impact.Rank.Adjoints
import Impact.Rank.Book
import Impact.Gap.Bound

/-! Eliminate each moment correction by exact adjoint identities.
The schedule can use any finite grid. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap Strict

variable {f g : ℝ → ℝ} {ι : Type} [Fintype ι]

theorem Adjoints.cell (h : Adjoints f g) (c : Cell) (hs : c.dom ⊆ unit.dom) :
    unit.mass (fun t => g t * (F (t-c.a)-F (t-c.b))) = c.mass f := by
  have he := (form_eq unit c h.cg (show Continuous (fun _ => (1:ℝ)) from continuous_const)).symm.trans
    (form_swap unit c h.cg continuous_const)
  simp only [mul_one,one_mul,row] at he
  exact he.trans (c.mass_congr fun u hu => h.adj u (hs hu))

theorem Adjoints.cancel (h : Adjoints f g) (r : Grid ι) (z : ι → ℝ) (b : ℝ) :
    unit.mass (fun t => g t * (response r z t + b)) =
      ∑ i, z i * (r.cell i).mass f := by
  have he : (fun t => g t*(response r z t+b)) = fun t =>
      (∑ i, z i * (g t*(F (t-(r.cell i).a)-F (t-(r.cell i).b)))) + b*g t := by
    ext t
    simp only [response,mul_add,Finset.mul_sum]
    rw [mul_comm (g t) b]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc := h.cg
  rw [he,Cell.mass_add _ (by fun_prop) (by fun_prop),Cell.mass_mul,h.mass,mul_zero,add_zero]
  unfold Cell.mass
  rw [integral_finset_sum _ (fun i _ => unit.intg (by fun_prop))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact congrArg (z i*·) (h.cell _ (r.inside i))

def signal (r : Grid ι) (m : ι → Mix) (b : ℝ) (t : ℝ) :=
  response r (fun i => cutInv*(m i).z) t+b

@[fun_prop] theorem signal_cont (r : Grid ι) (m : ι → Mix) (b : ℝ) :
    Continuous (signal r m b) := (inverse _ _).cf.add continuous_const

theorem shift (r : Grid ι) (m : ι → Mix) (hm : r.Balanced m) (b : ℝ) :
    (∑ i, (m i).x*(r.cell i).mass (signal r m b)) = cutInv*r.J m := by
  have hh : (∑ i, (m i).x*((r.cell i).len*b)) = 0 := by
    rw [show (∑ i, (m i).x*((r.cell i).len*b)) =
        (∑ i,(r.cell i).len*(m i).x)*b by
        rw [Finset.sum_mul];exact Finset.sum_congr rfl fun i _ => by ring,
      show (∑ i,(r.cell i).len*(m i).x) = 0 from hm,zero_mul]
  unfold signal
  simp only [Cell.mass_add _ (inverse _ _).cf continuous_const,mass_response,Cell.mass_const,
    mul_add,Finset.sum_add_distrib,hh,add_zero]
  unfold Tiles.J Tiles.mat
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def fieldProduct (r : Grid ι) (m : ι → Mix) (Y : ℝ → ℝ) :=
  ∑ i, (m i).z * (r.cell i).mass (cent Y)

def liability (r : Grid ι) (m : ι → Mix) := r.D m+cutInv*r.J m

def account (r : Grid ι) (m : ι → Mix) (Y C : ℝ → ℝ) :=
  liability r m-crossLoss*fieldProduct r m Y + unit.mass C

def tested (Y f g : ℝ → ℝ) (L j k : ℝ) (m : Mix) (t : ℝ) :=
  k*(m.cost+m.x*Y t)-(crossLoss*m.z)*cent Y t+
    j*(L*m.x-m.z*f t+g t*Y t/cutInv)

theorem tested_cont {Y : ℝ → ℝ} (h : Adjoints f g) (hy : Continuous Y) (L j k : ℝ)
    (m : Mix) : Continuous (tested Y f g L j k m) := by
  have hf := h.cf
  have hg := h.cg
  unfold tested
  fun_prop

theorem tested_cell {Y : ℝ → ℝ} (h : Adjoints f g) (hy : Continuous Y) (L j k : ℝ)
    (m : Mix) (d : Cell) :
    d.mass (tested Y f g L j k m) =
      k*(d.len*m.cost+m.x*d.mass Y)-crossLoss*(m.z*d.mass (cent Y))+
      j*(L*(d.len*m.x)-m.z*d.mass f+d.mass (fun t => g t*Y t)/cutInv) := by
  have hf := h.cf
  have hg := h.cg
  unfold tested
  rw [Cell.mass_add _ (by fun_prop) (by fun_prop),
    Cell.mass_sub _ (by fun_prop) (by fun_prop),
    Cell.mass_mul,Cell.mass_mul,Cell.mass_mul,
    Cell.mass_add _ (by fun_prop) (by fun_prop),
    Cell.mass_add _ (by fun_prop) (by fun_prop),
    Cell.mass_sub _ (by fun_prop) (by fun_prop),
    Cell.mass_const,Cell.mass_mul,Cell.mass_const,Cell.mass_mul]
  unfold Cell.mass
  rw [integral_div]
  ring

theorem tested_total (h : Adjoints f g) (L j k : ℝ)
    (r : Grid ι) (m : ι → Mix) (hm : r.Balanced m) (b : ℝ) :
    (∑ i, (r.cell i).mass (tested (signal r m b) f g L j k (m i))) =
      k*liability r m-crossLoss*fieldProduct r m (signal r m b) := by
  have hg := h.cg
  have he : unit.mass (fun t => g t*signal r m b t) =
      cutInv * (∑ i, (m i).z*(r.cell i).mass f) := by
    unfold signal
    rw [h.cancel,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [tested_cell h (signal_cont r m b),Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div]
  rw [r.sum_mass _ (unit.intg (show Continuous (fun t => g t * signal r m b t) by fun_prop)),
    he,mul_div_cancel_left₀ _ cutInv_pos.ne',shift r m hm b,
    show (∑ i, (r.cell i).len*(m i).x) = 0 from hm]
  unfold liability Tiles.D fieldProduct
  ring

end Impact.Rank
