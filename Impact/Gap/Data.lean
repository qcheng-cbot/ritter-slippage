import Impact.Gap.Totals
import Impact.Gap.Gram
/-!
Integer data for the certificate. We store the directed edge entries
and the fourth roots of the tangent nodes in base 2^128 and 2^32.
All quantities used by the proof are checked, including the index map.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

def off : ℕ := 10^18
def err : ℕ := 10^19

structure Node where
  i : ℕ
  l : ℕ
  z : ℕ
  r : ℕ
  a : ℕ
  y : ℕ
  H : Z
  L : ℕ
  R : ℕ
  diag : ℕ
  links : ℕ
  roots : ℕ
  vec : List ℕ
  tot : ℕ

def Node.m (u : Node) := u.L+u.R

def link (u v : Node) :=
  if v.i+2 ≤ u.i then (u.links >>> (128*v.i)) % 2^128 else 0

def conn (u v : Node) := link u v + link v u
def rootAt (u v : Node) := (u.roots >>> (32*v.i)) % 2^32

def dot : List ℕ → List ℕ → ℕ
  | x::xs, y::ys => x*y + dot xs ys
  | _,_ => 0

def near (n : ℕ) (u v : Node) :=
  let lhs := K + (if u.i == v.i then u.diag else 0) + off*(u.tot+v.tot)
  let rhs := conn u v + (if u.i == v.i then n*err else 0) + dot u.vec v.vec + n*off^2
  decide (lhs ≤ rhs+err) && decide (rhs ≤ lhs+err)

def ordered (u v : Node) :=
  decide (u.r ≤ v.z) && decide (u.z ≤ v.l) &&
    (decide (u.i+1 ≠ v.i) || ((u.r == v.z) && (u.z == v.l) && decide (u.z < v.z) &&
      decide (v.a*v.y ≤ v.a*u.z^4 + (v.z^4-u.z^4)*u.a)))

def pair (n : ℕ) (u v : Node) :=
  (decide (v.i ≤ u.i) || ordered u v) && (decide (u.i < v.i) || near n u v)

def dm (f : ℕ → Z) (l r : ℕ) := (f r).plus (f l).neg

def upperArm (l r : ℕ) := ((dm mom l r).scale S).plus ((dm cap l r).scale (l^4)).neg
def lowerArm (l r : ℕ) := ((dm cap l r).scale (r^4)).plus ((dm mom l r).scale S).neg

def weigh (l r e : ℕ) (v : Z) :=
  if l = r then e == 0
  else let d := denom*(r^4-l^4)
       decide (e*d+scaleR*v.b ≤ scaleR*v.a) && decide (scaleR*v.a ≤ (e+1)*d+scaleR*v.b)

def geom (n : ℕ) (u : Node) :=
  decide (u.l ≤ u.z) && decide (u.z ≤ u.r) && decide (u.r ≤ T) &&
  decide (u.y ≤ u.z^4) && (decide (u.i ≠ 0) || (u.z == 0)) &&
  (decide (u.i+1 ≠ n) || (u.z == T))

def consistent (n : ℕ) (u : Node) :=
  (u.vec.length == n) && (u.vec.sum == u.tot) &&
  (geom n u && weigh u.l u.z u.L (upperArm u.l u.z) && weigh u.z u.r u.R (lowerArm u.z u.r))

def linkSum (u : Node) : List Node → ℕ
  | [] => 0
  | v::vs => conn u v*v.m + linkSum u vs

def totalR : List Node → ℕ
  | [] => 0
  | v::vs => v.m+2 + totalR vs

def arithmetic (L : List Node) (u : Node) :=
  consistent L.length u && L.all (pair L.length u) &&
  decide (1000*(u.diag*(u.m+2) + u.H.b*scaleR) + 36*K*totalR L ≤
    1000*(u.H.a*scaleR + linkSum u L))

def walk : ℕ → List Node → Bool
  | _, [] => true
  | i, u::us => (u.i == i) && walk (i+1) us

def chain (L : List Node) := decide (0 < L.length) && walk 0 L

def after (L : List Node) (u : Node) := L[u.i+1]?.getD u

def HR (u v : Node) : Ramp := ⟨u.z^4,v.z^4,u.H,v.H⟩
def AR (u v : Node) : Ramp := ⟨u.z^4,v.z^4,⟨u.a,0⟩,⟨v.a,0⟩⟩
def fits (L : List Node) (u : Node) (bs : List Band) :=
  let v := after L u
  cover model (HR u v) (AR u v) (v.z^4) (u.z^4) bs

def corner (r : ℕ) (u v : Node) :=
  ((v.a == 0) && (link u v == 0)) ||
  decide (1600000*link u v*r^11 + 7588695*u.z^3*v.a*S*(7*u.z^4) <
    7588695*u.z^3*v.a*S*(11*r^4 + 7*v.y))

def corners (u w v b : Node) :=
  let r := rootAt u v
  decide (u.i ≤ v.i) || (decide (0 < r) && corner r u v && corner r u b &&
    corner r w v && corner r w b)

def edgeRow (L : List Node) (u : Node) :=
  decide (L.length ≤ u.i+1) || (L.zipWith (corners u (after L u)) L.tail).all id

def Ready (L : List Node) (u : Node) : Prop :=
  arithmetic L u = true ∧ edgeRow L u = true ∧ ∃ bands, fits L u bands = true

theorem Ready.cons {L : List Node} (u : Node) (rest : List Node)
    (hu : Ready L u) (hr : ∀ v ∈ rest, Ready L v) : ∀ v ∈ u::rest, Ready L v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|h
  · exact hu
  · exact hr _ h

theorem walk_point {L : List Node} {i : ℕ} (h : walk i L = true)
    (k : ℕ) (hk : k < L.length) : L[k].i = i+k := by
  induction L generalizing k i with
  | nil => simp at hk
  | cons u us ih =>
    simp only [walk,Bool.and_eq_true,beq_iff_eq] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have he := ih h.2 k (Nat.lt_of_succ_lt_succ hk)
      rw [show i+1+k=i+k.succ by omega] at he
      exact he

theorem index {L : List Node} (h : chain L = true) (i : Fin L.length) : (L.get i).i = i.val := by
  simpa using walk_point (Bool.and_eq_true_iff.mp h).2 i.val i.isLt

end Panels
end Impact.Gap
