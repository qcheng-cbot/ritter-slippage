import Impact.Cone.Row
import Impact.Cone.Weights
import Impact.Rank.Ticket
import Impact.Gap.Assemble

/-! An additional diagonal estimate with two retained linear moments.
All precision is allocated before factoring the integer matrix. -/
namespace Impact.Rank
open Gap Gap.Panels

structure Entry where
  node : Node
  site : Site
  diag : ℕ
  bends : ℕ
  digits : Cone.Row

def biasK : ℕ := 0
def tiltOffset : ℕ := 3000000000000000000
def tiltScale : ℕ := 10000000
def feeScale : ℕ := 2529565

def Entry.normed (u : Entry) (n : ℕ) := u.digits.correct n

def code (u v : Entry) : ℕ := ((u.bends >>> (32*v.node.i)) % 2^32)+1
def scaledConn (u v : Entry) :=
  link u.node v.node*code u v + link v.node u.node*code v u

def credit (u v : Entry) :=
  (4375000 * link u.node v.node + 2625000 * link v.node u.node) * v.node.m

def debit (u v : Entry) :=
  link u.node v.node * (1845435 * tiltScale^3 * (v.node.m+2) / (code u v)^3 + 1) +
  link v.node u.node * (95435 * (code v u)^5 * (v.node.m+2) / tiltScale^5 + 1)

def rowSum (f : Entry → Entry → ℕ) (u : Entry) : List Entry → ℕ
  | [] => 0
  | v::vs => f u v + rowSum f u vs

def pairNear (n : ℕ) (u v : Entry) : Bool :=
  let x := biasK + (if u.node.i == v.node.i then u.diag else 0) + tiltOffset*(u.digits.tot+v.digits.tot)
  let y := scaledConn u v + tiltScale*((if u.node.i == v.node.i then n*err else 0) +
    Cone.lookup n u.digits.fwd v.digits.rev + n*tiltOffset^2)
  let p := (tiltScale:ℤ)*((x:ℤ)+u.site.r1*v.site.r1+u.site.r2*v.site.r2)
  decide (p ≤ (y:ℤ)+(tiltScale:ℤ)*err) && decide ((y:ℤ) ≤ p+(tiltScale:ℤ)*err)

def Entry.pass (N : List Node) (M : List Entry) (u : Entry) :=
  u.normed N.length && (u.node.z == u.site.z) &&
  M.all (fun v => decide (u.node.i < v.node.i) || pairNear N.length u v) &&
  decide (feeScale*(u.diag*(u.node.m+2)+(u.node.H.b+u.site.fee*fieldScale)*scaleR) +
    rowSum debit u M ≤ feeScale*u.node.H.a*scaleR + rowSum credit u M)

theorem add_pass {N : List Node} {M : List Entry} (u : Entry) (rest : List Entry)
    (hu : Entry.pass N M u = true) (h : ∀ v ∈ rest, Entry.pass N M v = true) :
    ∀ v ∈ u::rest, Entry.pass N M v = true := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact hu
  exact h _ hv

structure MatrixData (N : List Node) (L : List Site) (M : List Entry) : Prop where
  nodes : M.map Entry.node = N
  sites : M.map Entry.site = L
  passes : ∀ u ∈ M, Entry.pass N M u = true

noncomputable section
variable {ι : Type} [Fintype ι]

def adjusted (C : ι → ι → ℝ) (a b : ι → ℝ) (i j : ι) :=
  C i j-(a i*a j+b i*b j)/2

omit [Fintype ι] in
theorem adjusted_edges (C : ι → ι → ℝ) (a b : ι → ℝ) (i j : ι) :
    Edges (adjusted C a b) i j = Edges C i j - a i*a j - b i*b j := by
  unfold Edges adjusted
  ring

theorem adjusted_sum (C : ι → ι → ℝ) (a b u : ι → ℝ) :
    ∑ i, ∑ j, Edges (adjusted C a b) i j * u i * u j =
    (∑ i, ∑ j, Edges C i j * u i * u j) - (∑ i, a i*u i)^2 - (∑ i, b i*u i)^2 := by
  simp only [adjusted_edges,sq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def tilt (u v : Entry) : ℝ := (code u v:ℝ)/tiltScale

theorem tilt_pos (u v : Entry) : 0 < tilt u v := by
  unfold tilt code tiltScale
  positivity

def Entry.factor (n : ℕ) (u : Entry) (i : Fin n) := digit u.digits.vec i.val - tiltOffset

theorem inner {n : ℕ} {u v : Entry} (h : u.normed n = true) (k : v.normed n = true) :
    Gram.inner (Entry.factor n u) (Entry.factor n v) =
      (Cone.lookup n u.digits.fwd v.digits.rev:ℝ) +
      (n:ℝ)*tiltOffset^2 - (tiltOffset:ℝ)*(u.digits.tot+v.digits.tot) := by
  rw [Cone.Row.middle h k]
  simp only [Entry.normed,Cone.Row.correct,Bool.and_eq_true,beq_iff_eq] at h k
  have he : ∀ a b d : ℝ, (a-d)*(b-d) = a*b - d*a - d*b + d^2 := by intros;ring
  simp only [Gram.inner,Entry.factor,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_digit n u.digits.vec h.1.1.1.1,sum_digit n v.digits.vec k.1.1.1.1,
    dot_digit n u.digits.vec v.digits.vec h.1.1.1.1 k.1.1.1.1,h.1.1.1.2,k.1.1.1.2]
  ring

theorem close_pair {n : ℕ} {u v : Entry} (hu : u.normed n = true)
    (hv : v.normed n = true) (he : pairNear n u v = true) :
    |((biasK:ℝ)-((link u.node v.node:ℝ)*tilt u v+(link v.node u.node:ℝ)*tilt v u
      -u.site.r1*v.site.r1-u.site.r2*v.site.r2)) +
      (if u.node.i=v.node.i then (u.diag:ℝ)-n*err else 0)
      - Gram.inner (Entry.factor n u) (Entry.factor n v)| ≤ (err:ℝ) := by
  rw [inner hu hv]
  let x := biasK + (if u.node.i = v.node.i then u.diag else 0) + tiltOffset*(u.digits.tot+v.digits.tot)
  let y := scaledConn u v + tiltScale*((if u.node.i = v.node.i then n*err else 0) +
    Cone.lookup n u.digits.fwd v.digits.rev + n*tiltOffset^2)
  let p := (tiltScale:ℤ)*((x:ℤ)+u.site.r1*v.site.r1+u.site.r2*v.site.r2)
  have hh : (p:ℝ) ≤ (y:ℝ)+tiltScale*err ∧ (y:ℝ) ≤ p+tiltScale*err := by
    have hg : p ≤ (y:ℤ)+(tiltScale:ℤ)*err ∧ (y:ℤ) ≤ p+(tiltScale:ℤ)*err := by
      simpa [pairNear,p,x,y] using he
    exact_mod_cast hg
  unfold p x y at hh
  unfold tilt
  split <;> rename_i h <;> simp [h,biasK,tiltScale,scaledConn] at hh ⊢ <;>
    apply abs_le.mpr <;> constructor <;> linarith only [hh]

end
end Impact.Rank

