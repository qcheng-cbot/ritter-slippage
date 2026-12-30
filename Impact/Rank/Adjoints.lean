import Impact.Rank.Beta
import Impact.Rank.BasisSound
/-! The test fields have zero average and reproduce the exact adjoint
at every point of the unit interval except possibly the initial endpoint. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap Strict

def matched : List ℤ → List ℤ → ℕ → Prop
  | [],[],_ => True
  | a::f,b::g,n => (a:ℝ) = b*beta n ∧ matched f g (n+1)
  | _,_,_ => False

def average : List ℤ → ℕ → ℝ
  | [],_ => 0
  | a::l,n => (a:ℝ)/(n+1)+average l (n+1)

def ValidBasis (q : Basis) : Prop :=
  0 < q.den ∧ matched q.f q.g 0 ∧ average q.g 0 = 0

structure Adjoints (f g : ℝ → ℝ) : Prop where
  cf : Continuous f
  cg : Continuous g
  mass : unit.mass g = 0
  adj : ∀ t ∈ unit.dom, future g t = f t

variable {f g : ℝ → ℝ} {t : ℝ}

theorem future_linear (hf : Continuous f) (hg : Continuous g) (u a b : ℝ) :
    future (fun t => a*f t + b*g t) u = a*future f u + b*future g u := by
  have he : (fun t => G (t-u)*(a*f t+b*g t)) =
      fun t => a*(G (t-u)*f t)+b*(G (t-u)*g t) := by ext;ring
  unfold future
  rw [he,Cell.mass,integral_add ((future_int hf u).const_mul a)
    ((future_int hg u).const_mul b),integral_const_mul,integral_const_mul]
  rfl

theorem Adjoints.linear {p q : ℝ → ℝ} (h : Adjoints f g) (k : Adjoints p q) (a b : ℝ) :
    Adjoints (fun t => a*f t+b*p t) (fun t => a*g t+b*q t) := by
  have hc := h.cf
  have hd := h.cg
  have he := k.cf
  have hf := k.cg
  refine ⟨by fun_prop,by fun_prop,?_,?_⟩
  · rw [Cell.mass_add unit (by fun_prop) (by fun_prop),Cell.mass_mul,Cell.mass_mul,h.mass,k.mass]
    ring
  intro t ht
  rw [future_linear hd hf,h.adj t ht,k.adj t ht]

theorem Adjoints.none : Adjoints (fun _ => 0) (fun _ => 0) := by
  refine ⟨continuous_const,continuous_const,by simp [Cell.mass],?_⟩
  intros
  simp [future,Cell.mass]

@[fun_prop] theorem poly_cont (q : List ℤ) : Continuous (poly q) := by
  induction q with
  | nil => exact continuous_const
  | cons c q ih =>
    change Continuous (fun x => (c:ℝ)+x*poly q x)
    fun_prop

@[fun_prop] theorem part_cont (q : List ℤ) (e d : ℕ) : Continuous (part q e d) := by
  have hh : Continuous r4 := (continuous_const.sub continuous_id).rpow_const
    (fun _ => Or.inr (by norm_num))
  unfold part
  fun_prop

def prim (q : List ℤ) (k : ℕ) (x : ℝ) := (1-x)^k*poly q (1-x)

@[fun_prop] theorem prim_cont (q : List ℤ) (k : ℕ) : Continuous (prim q k) := by
  unfold prim
  fun_prop

theorem prim_eq (a : ℤ) (q : List ℤ) (k : ℕ) :
    prim (a::q) k = fun t => (a:ℝ)*(1-t)^k+1*prim q (k+1) t := by
  ext
  simp only [prim,poly,pow_succ]
  ring

theorem prim_mass (q : List ℤ) (n : ℕ) : unit.mass (prim q n) = average q n := by
  induction q generalizing n with
  | nil => simp [prim,poly,Cell.mass,average]
  | cons c q ih =>
    rw [prim_eq,Cell.mass_add unit (by fun_prop) (by fun_prop),Cell.mass_mul,Cell.mass_mul,
      mass_pow,ih,average]
    ring

theorem prim_adj {a b : List ℤ} {n : ℕ} (h : matched a b n) (ht : t ∈ unit.dom) :
    future (prim b n) t = prim a n t * r4 t ^3 := by
  induction a generalizing b n with
  | nil =>
    cases b with
    | cons => simp [matched] at h
    | nil => simp [prim,poly,future,Cell.mass]
  | cons c a ih =>
    cases b with
    | nil => simp [matched] at h
    | cons d b =>
      rw [matched] at h
      rw [prim_eq,prim_eq,future_linear (by fun_prop) (by fun_prop),future_pow ht,ih h.2,h.1]
      ring

theorem ValidBasis.good {p : Basis} (h : ValidBasis p) : Adjoints p.F p.G := by
  have he : p.G = fun t => (p.den:ℝ)⁻¹ * prim p.g 0 t := by
    ext;simp only [Basis.G,part,prim,pow_zero];ring
  have hf : p.F = fun t => (p.den:ℝ)⁻¹ * (prim p.f 0 t * r4 t^3) := by
    ext;simp only [Basis.F,part,prim,pow_zero];ring
  refine ⟨part_cont _ _ _,part_cont _ _ _,?_,?_⟩
  · rw [he,Cell.mass_mul,prim_mass,h.2.2,mul_zero]
  intro u hu
  have hl := future_linear (prim_cont p.g 0) (prim_cont p.g 0) u (p.den:ℝ)⁻¹ 0
  simp only [zero_mul,add_zero] at hl
  rw [he,hf,hl,prim_adj h.2.1 hu]

theorem linear_ok {Q : List Basis} (h : ∀ q ∈ Q, ValidBasis q) (w : List ℤ) :
    Adjoints (lin Basis.F w Q) (lin Basis.G w Q) := by
  induction w generalizing Q with
  | nil => exact Adjoints.none
  | cons a w ih =>
    cases Q with
    | nil => exact Adjoints.none
    | cons p ps =>
      have hb := ((h p List.mem_cons_self).good).linear
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq)) ((a:ℝ)/priceScale) 1
      simp only [one_mul] at hb
      exact hb

end Impact.Rank
