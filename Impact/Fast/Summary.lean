import Impact.Fast.Merge
import Impact.Fast.Bins
/-! Compute the part of a key needed for the two costs. A channel gives
the rate, signed root and energy of one letter at fixed aggregate counts. -/
namespace Impact.Fast
open Numeric
variable {α : Type} {k B : ℕ}

abbrev Input (k : ℕ) (α : Type) := Word (N k) α

def rangeBound (k B : ℕ) := N k * B + N k ^ 2 + 2*N k
abbrev Box (k B : ℕ) := Bin (D k) (rangeBound k B)
abbrev Key (k B : ℕ) := Box k B × Box k B × (Basis k → Box k B)

structure Channel (α : Type) where
  x : α → ℚ
  z : α → Eval
  e : α → ℚ

def gate (p : ℕ) (f : Index k → Eval) (i : Index k) : Eval :=
  if i.val < p then f i else const 0

theorem gate_good {f : Index k → Eval} {x : Signal k}
    (h : ∀ i, Good (f i) (x i)) (p : ℕ) (i : Index k) :
    Good (gate p f i) (early p x i) := by
  unfold gate early
  split
  · exact h _
  · simpa only [Rat.cast_zero] using good_const 0

namespace Channel
variable (c : Channel α)

def costA (p : ℕ) (u : Input k α) :=
  Numeric.sum (gate p (fun i => const (c.e (u i))))

def costJ (p : ℕ) (u : Input k α) :=
  Numeric.sum fun i => Numeric.sum fun j =>
    mul (mul (qW i j) (gate p (fun i => const (c.x (u i))) i))
      (gate p (fun j => c.z (u j)) j)

def cache (p : ℕ) (u : Input k α) (b : Basis k) :=
  Numeric.sum fun j =>
    mul (const (pastDiff p j b)) (gate p (fun j => c.z (u j)) j)

def key (B : ℕ) (p : ℕ) (u : Input k α) : Key k B :=
  let f := bucket (D k) (rangeBound k B)
  (f (c.costA p u),f (c.costJ p u),fun b => f (c.cache p u b))

structure Spec (c : Channel α) (B : ℕ) where
  z : α → ℝ
  exactZ : ∀ a, Good (c.z a) (z a)
  speed : ∀ a, |(c.x a : ℝ)| ≤ 1
  root : ∀ a, |z a| ≤ 1
  energy : ∀ a, |(c.e a : ℝ)| ≤ B

noncomputable section
def X (u : Input k α) : Signal k := fun i => (c.x (u i):ℝ)
def E (u : Input k α) : Signal k := fun i => (c.e (u i):ℝ)
def A (u : Input k α) := ∑ i, c.E u i

theorem goodA (p : ℕ) (u : Input k α) :
    Good (c.costA p u) (∑ i, early p (c.E u) i) :=
  Good.sum (gate_good (fun i => good_const (c.e (u i))) p)

namespace Spec
variable {c : Channel α} (h : c.Spec B)

def Z (u : Input k α) : Signal k := fun i => h.z (u i)
def J (u : Input k α) := flow (c.X u) (h.Z u)

theorem goodJ (p : ℕ) (u : Input k α) :
    Good (c.costJ p u) (flow (early p (c.X u)) (early p (h.Z u))) := by
  apply Good.sum
  intro i
  apply Good.sum
  intro j
  exact ((qW_good (N_pos k) i j).mul
    (gate_good (fun r => good_const (c.x (u r))) p i)).mul
      (gate_good (fun r => h.exactZ (u r)) p j)

theorem goodCache (p : ℕ) (u : Input k α) (b : Basis k) :
    Good (c.cache p u b) (moment p (h.Z u) b) :=
  Good.sum (fun j => (good_const (pastDiff p j b)).mul (gate_good (fun r => h.exactZ (u r)) p j))

include h in
theorem boundA (p : ℕ) (u : Input k α) :
    |∑ i, early p (c.E u) i| ≤ (rangeBound k B:ℝ) := by
  refine (index_bound (early_le (x:=c.E u) (fun i => h.energy _) p)).trans ?_
  unfold rangeBound
  push_cast;linarith [sq_nonneg (N k:ℝ),Nat.cast_nonneg (α:=ℝ) (N k)]

theorem boundJ (p : ℕ) (u : Input k α) :
    |flow (early p (c.X u)) (early p (h.Z u))| ≤ (rangeBound k B:ℝ) := by
  refine (flow_le (early_le (fun i => h.speed (u i)) p)
    (early_le (fun i => h.root (u i)) p)).trans ?_
  unfold rangeBound
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (N k),mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N k)) (Nat.cast_nonneg B)]

theorem boundCache (p : ℕ) (u : Input k α) (b : Basis k) :
    |moment p (h.Z u) b| ≤ (rangeBound k B:ℝ) := by
  refine (moment_le (fun i => h.root (u i)) p b).trans ?_
  unfold rangeBound
  push_cast
  linarith [sq_nonneg (N k:ℝ),mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N k)) (Nat.cast_nonneg B)]

end Spec
end
end Channel
end Impact.Fast
