import Impact.Rank.Project
import Impact.Cone.Tiles

/-! The two projection coordinates on each sheet are linear transforms
of a fixed pair.  The test does not need an invertibility assumption. -/
noncomputable section
namespace Impact.Cone
open Rank Gap Gap.Panels

def Frame.maps (f : Frame) (u v : Site) :=
  (1000000*v.r1 == f.p*u.r1+f.q*u.r2) && (1000000*v.r2 == f.r*u.r1+f.s*u.r2)

def Frame.agree (f : Frame) : List Site → List Site → Bool
  | [],[] => true
  | u::us,v::vs => f.maps u v && f.agree us vs
  | _,_ => false

variable {f : Frame} {N : List Node} {L W : List Site} {M P : List Entry}

theorem Frame.agree_at (h : f.agree L W = true) {i : ℕ} (hi : i < L.length)
    (hj : i < W.length) : f.maps L[i] W[i] = true := by
  induction L generalizing W i with
  | nil => simp at hi
  | cons u L ih =>
    cases W with
    | nil => simp at hj
    | cons v W =>
      rw [agree,Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ j => exact ih h.2 (by simpa using hi) (by simpa using hj)

theorem joined (d : MatrixData N L M) (e : MatrixData N W P)
    (h : f.agree L W = true) (i : Fin N.length) :
    e.a i = f.X (d.a i) (d.b i) ∧ e.b i = f.Y (d.a i) (d.b i) := by
  have hh : f.maps (d.row i).site (e.row i).site = true := by
    rw [d.local_site,e.local_site]
    exact Frame.agree_at h _ _
  simp only [Frame.maps,Bool.and_eq_true,beq_iff_eq] at hh
  have hr : (1000000:ℝ)*(e.row i).site.r1 = (f.p:ℝ)*(d.row i).site.r1 +
      (f.q:ℝ)*(d.row i).site.r2 := by exact_mod_cast hh.1
  have hs : (1000000:ℝ)*(e.row i).site.r2 = (f.r:ℝ)*(d.row i).site.r1 +
      (f.s:ℝ)*(d.row i).site.r2 := by exact_mod_cast hh.2
  unfold MatrixData.a MatrixData.b Frame.X Frame.Y
  norm_num [fieldScale]
  constructor <;> linarith only [hr,hs]

theorem joined_sum (r : Run N) (d : MatrixData N L M) (e : MatrixData N W P)
    (h : f.agree L W = true) {x : ℝ → ℝ} (hx : Continuous x) :
    let A := unit.mass (projected N d.a x)
    let B := unit.mass (projected N d.b x)
    unit.mass (projected N e.a x) = f.X A B ∧ unit.mass (projected N e.b x) = f.Y A B := by
  dsimp only
  simp only [projected_eq r _ hx,Frame.X,Frame.Y,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.sum_div]
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    rw [(joined d e h i).1,Frame.X]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [(joined d e h i).2,Frame.Y]
    ring

def Bad (L : List Site) (x y : ℝ) := ∃ e, Ledger L x y e ∧ e < x^2+y^2

def Certified (N : List Node) (W : List Site) :=
  ∃ (P : List Entry) (Q : List Basis), MatrixData N W P ∧
    List.IsChain (Checked Q) W ∧ ∀ q ∈ Q, ValidBasis q

def AllBad (N : List Node) (L : List Site) (x y : ℝ) :=
  ∀ (f : Frame) (W : List Site), Certified N W → f.agree L W = true →
    Bad W (f.X x y) (f.Y x y)

end Impact.Cone
