import Impact.Phase.Response
/-! Centered differences control two errors when doubling the lag.
Writing these separately avoids taking any derivative of the control. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize
open Relax hiding cut reflect

def part (T : (ℝ → ℝ) → ℝ → ℝ) (p v a b : ℝ → ℝ) (c r h t : ℝ) :=
  cut c r t * diff (T (localize p c r)) h t - coeff a b c r t * diff (T v) h t

def shiftCost (r K l V : ℝ) := taper r*3+lipCo r K l*(3*V)
def errCost (r l M K V d : ℝ) := residueBound (lockBound r l M K V) d + 2*shiftCost r K l V

structure Two (B : ℝ → ℝ → ℝ) (h t D : ℝ) : Prop where
  fst : |B (2*h) t-2*B h t| ≤ D*h^(3/2:ℝ)
  snd : |B (2*h) t-2*B h (t+h)| ≤ D*h^(3/2:ℝ)

variable {p v a b : ℝ → ℝ} {c r d K l M V t h u : ℝ} {T : (ℝ → ℝ) → ℝ → ℝ}

theorem Local.err_pos (hv : Local p v a b c r l M K V) (s : Slice c r d) :
    0 < errCost r l M K V d := by
  have he := residue_pos hv.pos s.margin
  have hk := lipCo_pos hv.radius hv.plus.pos hv.plus.low
  have ht := taper_pos hv.radius
  have hn := hv.val.nn
  unfold errCost shiftCost;positivity

theorem Local.part_meas (hv : Local p v a b c r l M K V) (hT : Response T) (h : ℝ) :
    Measurable (part T p v a b c r h) := by
  have hd {f : ℝ → ℝ} (hf : Nice f) : Measurable (diff (T f) h) :=
    ((hT.meas hf).comp (measurable_id.add measurable_const)).sub (hT.meas hf)
  exact ((cut_nice _ _).meas.mul (hd ⟨_,locField hv.p1 _ _⟩)).sub
    ((hv.plus.co_nice hv.minus _ _).meas.mul (hd ⟨_,hv.val⟩))

theorem part_zero (T p v a b h) (ht : cut c r t = 0) : part T p v a b c r h t = 0 := by
  simp [part,coeff,ht]

theorem Local.part_bound (hv : Local p v a b c r l M K V) (hT : Response T)
    (s : Slice c r d) (hh : 0 < h) (hu : h ≤ r/2) (h1 : h ≤ 1) (t : ℝ) :
    |part T p v a b c r h t| ≤ 3+(1/l)*(3*V) := by
  have hl := hv.plus.low
  have hn := hv.val.nn
  by_cases ht : cut c r t = 0
  · rw [part_zero _ _ _ _ _ _ ht,abs_zero];positivity
  obtain ⟨H,I,_⟩ := s.triple (outside s.radius ht) hh hu
  have hm : rad h ≤ 1 := by rw [rad_eq hh.le];exact Real.rpow_le_one hh.le h1 (by norm_num)
  have hi := hT.delta (locField hv.p1 c r) (s.mem H) (s.mem I)
  have hj := hT.delta hv.val (s.mem H) (s.mem I)
  unfold part
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (cut_abs _ _ _)).trans
    (hi.trans (by linarith))) (mul_le_mul (hv.plus.co hv.minus _ _ _)
      (hj.trans (mul_le_of_le_one_right (by positivity) hm)) (abs_nonneg _) (by positivity))

def offDiag (g f e k : ℝ → ℝ) (t h u : ℝ) :=
  (e t-e (t+h))*diff g h u-(k t-k (t+h))*diff f h u

theorem Local.offset (hv : Local p v a b c r l M K V) (hT : Response T) (hh : 0 < h)
    (t : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hw : u+h ∈ Icc (0:ℝ) 1) :
    |offDiag (T (localize p c r)) (T v) (cut c r) (coeff a b c r) t h u| ≤
    shiftCost r K l V*h^(3/2:ℝ) := by
  have ht := cut_reg c hv.radius t (t+h)
  have hk := hv.plus.regular hv.minus c hv.radius t (t+h)
  rw [add_sub_cancel_left,abs_sub_comm] at ht hk
  have he := hT.delta (locField hv.p1 c r) hu hw
  have hf := hT.delta hv.val hu hw
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul ht he (abs_nonneg _) ((abs_nonneg _).trans ht))
    (mul_le_mul hk hf (abs_nonneg _) ((abs_nonneg _).trans hk))).trans_eq ?_
  rw [shiftCost,←rad_sq hh];ring

theorem Local.two (hv : Local p v a b c r l M K V) (hT : Response T) (s : Slice c r d)
    (ht : t ∈ win c r) (hh : 0 < h) (hu : h ≤ r/2) (h1 : h ≤ 1) :
    Two (part T p v a b c r) h t (errCost r l M K V d) := by
  obtain ⟨H,I,J⟩ := s.triple ht hh hu
  have he := hv.bend hT s ht hh hu h1
  have hf := hv.offset hT hh t (s.mem H) (s.mem I)
  have hg := hv.offset hT hh t (s.mem I) (by rw [show t+h+h=t+2*h by ring];exact s.mem J)
  simp only [offDiag,Phase.bend,diff,add_sub_cancel_right,show t+h+h=t+2*h by ring,abs_le] at he hf hg
  constructor <;> simp only [part,diff,errCost,show t+h+h=t+2*h by ring,abs_le] <;>
    constructor <;> linarith only [he.1,he.2,hf.1,hf.2,hg.1,hg.2]

end Impact.Phase

