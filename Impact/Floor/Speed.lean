import Impact.Floor.Duo
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix} {i j : Fin n}

def amp (h : ℝ) (i : Fin n) := if toEnd h i ≤ tiny then h else 0
def base (h : ℝ) (i : Fin n) := Real.sqrt (1-amp h i^2)
def signB (b : Fin 2) : ℝ := if b=0 then -1 else 1
@[simp] theorem signB_zero : signB 0 = -1 := if_pos rfl
@[simp] theorem signB_one : signB 1 = 1 := if_neg (by decide)
@[simp] theorem signB_abs (b : Fin 2) : |signB b| = 1 := by unfold signB;split <;> norm_num

structure Small (n : ℕ) (h : ℝ) : Prop extends Step n h where
  short : h ≤ tiny

theorem _root_.Impact.Mesh.Step.range_amp (hn : Step n h) (i : Fin n) : 0 ≤ amp h i ∧ amp h i ≤ h := by
  unfold amp
  split <;> simp [hn.pos.le]

theorem _root_.Impact.Mesh.Step.amp_sq (hn : Step n h) (i : Fin n) :
    amp h i^2 ≤ h*amp h i := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hn.range_amp i).2 (hn.range_amp i).1

theorem _root_.Impact.Mesh.Step.base_sq (hn : Step n h) (i : Fin n) :
    base h i ^ 2 = 1 - amp h i ^ 2 := by
  apply Real.sq_sqrt
  exact sub_nonneg.mpr (pow_le_one₀ (hn.range_amp i).1 ((hn.range_amp i).2.trans hn.le))

theorem base_nn (h : ℝ) (i : Fin n) : 0 ≤ base h i := Real.sqrt_nonneg _

theorem _root_.Impact.Mesh.Step.base_le (hn : Step n h) (i : Fin n) : base h i ≤ 1 := by
  nlinarith only [hn.base_sq i,sq_nonneg (amp h i)]

theorem _root_.Impact.Mesh.Step.trans_by (hn : Step n h) (i : Fin n) : |base h i-1| ≤ h*amp h i := by
  rw [abs_of_nonpos (sub_nonpos.mpr (hn.base_le _))]
  linarith only [hn.base_sq i,hn.amp_sq i,
    mul_le_of_le_one_right (base_nn h i) (hn.base_le i)]

theorem Small.factor (hn : Small n h) (i : Fin n) (b : Fin 2) :
    0 ≤ base h i + signB b*amp h i := by
  have he := (hn.toStep.range_amp i).2.trans (hn.short.trans tiny_small)
  have hg : amp h i ≤ base h i := by
    apply (pow_le_pow_iff_left₀ (hn.toStep.range_amp i).1 (base_nn h i) (by decide : 2 ≠ 0)).mp
    rw [hn.toStep.base_sq]
    linarith only [pow_le_pow_left₀ (hn.toStep.range_amp i).1 he 2]
  unfold signB
  split <;> linarith only [hg,base_nn h i,(hn.toStep.range_amp i).1]

def moved (hn : Small n h) (w : Fin n → Mix) (k : Fin n × Fin 2) :=
  (w k.1).mul _ (hn.factor k.1 k.2)

def dx (h : ℝ) (w : Fin n → Mix) (i : Fin n) := 2*base h i*amp h i*readX w i
def dz (h : ℝ) (w : Fin n → Mix) (i : Fin n) := amp h i*readZ w i
def ez (h : ℝ) (w : Fin n → Mix) (i : Fin n) := (base h i-1)*readZ w i

end Impact.Floor
