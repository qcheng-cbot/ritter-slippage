import Impact.Rank.Slots

/-! An integer at a large radix, with an upper bound for the sum of the
absolute coefficients of an associated homogeneous form. -/
namespace Impact.Rank
open Finset

structure Packed where
  val : ℤ
  cap : ℕ
namespace Packed

def add (a b : Packed) : Packed := ⟨a.val+b.val,a.cap+b.cap⟩
def neg (a : Packed) : Packed := ⟨-a.val,a.cap⟩
def sub (a b : Packed) : Packed := a.add b.neg
def mul (a b : Packed) : Packed := ⟨a.val*b.val,a.cap*b.cap⟩
def pow (a : Packed) (n : ℕ) : Packed := ⟨a.val^n,a.cap^n⟩
def coeff (c : ℤ) : Packed := ⟨c,c.natAbs⟩
def X (k : ℕ) : Packed := ⟨Slots.base k,1⟩
def Y : Packed := ⟨1,1⟩

def test (a : Packed) (k d : ℕ) : Bool :=
  let m := Slots.mask k (d+1)
  decide (a.cap < 2^k) && ((a.val+m).toNat &&& m == m)

def Holds (k : ℕ) (x y : ℝ) (d : ℕ) (a : Packed) (v : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℤ) (i : ι → ℕ),
    (∀ j, i j ≤ d) ∧ (∑ j, (c j).natAbs) ≤ a.cap ∧
    a.val = ∑ j, c j * (Slots.base k : ℤ)^(i j) ∧
    v = ∑ j, (c j : ℝ) * (x^(i j)*y^(d-i j))

namespace Holds
variable {k d e : ℕ} {x y v w : ℝ} {a b : Packed}

theorem cn (k : ℕ) (x y : ℝ) (c : ℤ) : Holds k x y 0 (coeff c) c := by
  refine ⟨Unit,inferInstance,fun _ => c,fun _ => 0,?_⟩
  simp [coeff]

theorem left (k : ℕ) (x y : ℝ) : Holds k x y 1 (X k) x := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,?_⟩
  simp [X]

theorem right (k : ℕ) (x y : ℝ) : Holds k x y 1 Y y := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 0,?_⟩
  simp [Y]

theorem neg (ha : Holds k x y d a v) : Holds k x y d a.neg (-v) := by
  obtain ⟨ι,inst,c,i,hi,hb,hv,he⟩ := ha
  refine ⟨ι,inst,fun j => -c j,i,hi,by simpa [Packed.neg] using hb,?_,?_⟩
  · simp [Packed.neg,hv]
  simp [he]

theorem add (ha : Holds k x y d a v) (hb : Holds k x y d b w) :
    Holds k x y d (a.add b) (v+w) := by
  obtain ⟨ι,inst,c,i,hi,hc,hv,he⟩ := ha
  obtain ⟨κ,inst',r,j,hj,hr,hw,hf⟩ := hb
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim c r,Sum.elim i j,?_,?_,?_,?_⟩
  · exact fun t => by cases t with | inl l => exact hi l | inr l => exact hj l
  · rw [Fintype.sum_sum_type]
    exact add_le_add hc hr
  · simp [Fintype.sum_sum_type,Packed.add,hv,hw]
  simp [Fintype.sum_sum_type,he,hf]

theorem sub (ha : Holds k x y d a v) (hb : Holds k x y d b w) :
    Holds k x y d (a.sub b) (v-w) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem mul (ha : Holds k x y d a v) (hb : Holds k x y e b w) :
    Holds k x y (d+e) (a.mul b) (v*w) := by
  obtain ⟨ι,inst,c,i,hi,hc,hv,he⟩ := ha
  obtain ⟨κ,inst',r,j,hj,hr,hw,hf⟩ := hb
  refine ⟨ι × κ,inferInstance,fun z => c z.1*r z.2,fun z => i z.1+j z.2,
    fun z => Nat.add_le_add (hi _) (hj _),?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,Int.natAbs_mul,←mul_sum,←sum_mul]
    exact Nat.mul_le_mul hc hr
  · simp only [Fintype.sum_prod_type,Packed.mul,hv,hw,sum_mul,mul_sum,pow_add]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun o _ => by ring
  rw [Fintype.sum_prod_type,he,hf,sum_mul]
  apply sum_congr rfl
  intro l _
  rw [mul_sum]
  apply sum_congr rfl
  intro o _
  dsimp
  have hp : d+e-(i l+j o) = d-i l+(e-j o) := by have := hi l;have := hj o;omega
  rw [hp,pow_add,pow_add,Int.cast_mul]
  ring

theorem pow (ha : Holds k x y d a v) (n : ℕ) :
    Holds k x y (d*n) (a.pow n) (v^n) := by
  induction n with
  | zero =>
    have h := cn k x y 1
    simpa [Packed.pow,coeff] using h
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ]
    have hh : a.pow (n+1) = (a.pow n).mul a := by simp [Packed.pow,Packed.mul,pow_succ]
    rw [hh]
    exact ih.mul ha

theorem nonneg (ha : Holds k x y d a v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : a.test k d = true) : 0 ≤ v := by
  obtain ⟨ι,inst,c,i,hi,hb,hv,he⟩ := ha
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  have hw : ∀ l ∈ (univ : Finset ι), i l ∈ range (d+1) :=
    fun l _ => mem_range.mpr (Nat.lt_succ_of_le (hi l))
  let p (j : ℕ) := ∑ l with i l = j, c l
  have hg : a.val = ∑ j ∈ range (d+1), p j * (Slots.base k : ℤ)^j := by
    rw [hv,←sum_fiberwise_of_maps_to hw]
    apply sum_congr rfl
    intro j _
    unfold p
    rw [sum_mul]
    exact sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]
  have hh : ∀ j < d+1, (p j).natAbs < 2^k := by
    intro j _
    suffices he' : (p j).natAbs ≤ ∑ l, (c l).natAbs from lt_of_le_of_lt (he'.trans hb) ht.1
    have hs := sum_le_sum_of_subset (f := fun l => (c l).natAbs)
      (filter_subset (fun l => i l = j) univ)
    refine le_trans ?_ hs
    rw [←Nat.cast_le (α := ℤ),Nat.cast_sum,Int.natCast_natAbs]
    simp only [p,Int.natCast_natAbs]
    exact abs_sum_le_sum_abs _ _
  have hs := Slots.sign k (d+1) p a.val hg hh ht.2
  rw [he,←sum_fiberwise_of_maps_to hw]
  apply sum_nonneg
  intro j hj
  have hh' : 0 ≤ (p j : ℝ) := by exact_mod_cast hs j (mem_range.mp hj)
  have hm : 0 ≤ (p j : ℝ)*(x^j*y^(d-j)) := by positivity
  unfold p at hm
  rw [Int.cast_sum,sum_mul] at hm
  convert hm using 1
  exact sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]

end Holds
end Packed
end Impact.Rank
