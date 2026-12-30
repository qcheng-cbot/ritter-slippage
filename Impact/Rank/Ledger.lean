import Impact.Rank.Integrate
import Impact.Rank.Trap
/-! Reduction of the integrated result to two rules with finite data.
Both price lists and the two projected fields share the same time knots. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap Gap.Panels

structure Fields (L : List Site) (Y A B C : ℝ → ℝ) : Prop where
  order : Mesh L
  ia : IntegrableOn A unit.dom
  ib : IntegrableOn B unit.dom
  ic : IntegrableOn C unit.dom
  cover : ∀ t ∈ unit.dom, ∃ (n : ℕ) (hn : n+1 < L.length),
    Window L[n].z L[n+1].z t ∧
    A t = ell t * pull t (arc L[n].z L[n+1].z t L[n].r1 L[n+1].r1) * eta (third (Y t)) ∧
    B t = ell t * pull t (arc L[n].z L[n+1].z t L[n].r2 L[n+1].r2) * eta (third (Y t)) ∧
    C t = ell t * level t (arc L[n].z L[n+1].z t L[n].fee L[n+1].fee) * third (Y t)^8

structure Ledger (L : List Site) (x y e : ℝ) : Prop where
  edges : ∀ (k : ℕ) (g : List Guard) (s : Slope) (p : List Cap),
    1 ≤ k → assured k L g = true → s.caps L g p = true → s.afford L p = true →
    Outside s.dir.rate |s.dir.proj x y| e
  span : ∀ (t : Ticket) (p : List Pay), t.portion L p = true → t.afford L p = true →
    Span t.side.rate |t.side.proj x y| e t.l t.h

def Dir.project (d : Dir) (A B : ℝ → ℝ) (t : ℝ) := d.proj (A t) (B t)

variable {L : List Site} {Q : List Basis} {Y A B C : ℝ → ℝ}
    {ι : Type} [Fintype ι]

theorem Fields.ig (hs : Fields L Y A B C) (d : Dir) :
    IntegrableOn (d.project A B) unit.dom :=
  ((hs.ia.const_mul (d.a:ℝ)).add (hs.ib.const_mul (d.b:ℝ))).div_const _

theorem Fields.project (hs : Fields L Y A B C) (d : Dir) :
    unit.mass (d.project A B) = d.proj (unit.mass A) (unit.mass B) := by
  unfold Dir.project Dir.proj Dir.dot Cell.mass
  rw [integral_div,integral_add (hs.ia.const_mul _) (hs.ib.const_mul _),
    integral_const_mul,integral_const_mul]

theorem Dir.eval_scaled (d : Dir) (x y v w : ℝ) :
    d.proj (v*x*w) (v*y*w) = v*d.proj x y*w := by unfold proj dot;ring

theorem Ticket.budget {t : Ticket} {P : List Pay}
    (hl : Mesh L) (ha : t.afford L P = true) :
    unit.mass (priceLine Pay.fee L P) ≤ t.side.rate*t.l*t.h := by
  simp only [afford,Bool.and_eq_true,decide_eq_true_eq] at ha
  have he : (integralCode Pay.cash L P:ℝ)*scale^2 ≤
      (fieldScale:ℝ)*T*priceScale*t.side.c*t.l*t.h := by exact_mod_cast ha.2
  refine (price_total Pay.fee Pay.cash (fun _ => rfl) hl P).trans ?_
  unfold Dir.rate
  have h1 := Tpos
  have h2 : 0 < (scale:ℝ) := by norm_num [scale]
  have h3 : 0 < (priceScale:ℝ) := by norm_num [priceScale]
  have h4 : 0 < (fieldScale:ℝ) := by norm_num [fieldScale]
  field_simp
  linarith only [he]

def Cap.fee (p : Cap) := (1:ℝ)/priceScale*p.bill

theorem Slope.budget {s : Slope} {P : List Cap}
    (hl : Mesh L) (ha : s.afford L P = true) :
    unit.mass (priceLine Cap.fee L P) ≤ s.dir.rate := by
  simp only [afford,decide_eq_true_eq] at ha
  have he : (integralCode Cap.bill L P:ℝ)*scale^2 ≤
      (fieldScale:ℝ)*T*priceScale*s.dir.c := by exact_mod_cast ha
  refine (price_total Cap.fee Cap.bill (fun _ => rfl) hl P).trans ?_
  unfold Dir.rate
  have h1 := Tpos
  have h2 : 0 < (scale:ℝ) := by norm_num [scale]
  have h3 : 0 < (priceScale:ℝ) := by norm_num [priceScale]
  have h4 : 0 < (fieldScale:ℝ) := by norm_num [fieldScale]
  field_simp
  linarith only [he]

theorem Fields.local_span (hs : Fields L Y A B C) (hc : List.IsChain (Checked Q) L)
    (hv : ∀ q ∈ Q, ValidBasis q) {k : Ticket} {P : List Pay} (hp : k.portion L P = true) :
    Supports Y (k.side.project A B) C (lin Basis.F k.w Q) (lin Basis.G k.w Q)
      (priceLine Pay.fee L P) k.L (k.l+k.h:ℝ) k.mu k.mult := by
  intro t ht
  obtain ⟨i,hi,hw,ha,hb,hd⟩ := hs.cover t ht
  have hv' := (hc.getElem i hi).vertex hw (fun q hq => (hv q hq).1) k
  have he := align hp
  have hl := he.length_eq
  have hg := he.get (Nat.lt_of_succ_lt hi) (by omega)
  have hh := he.get hi (by omega)
  refine ⟨k.side.proj (pull t (arc L[i].z L[i+1].z t L[i].r1 L[i+1].r1))
    (pull t (arc L[i].z L[i+1].z t L[i].r2 L[i+1].r2)),_,_,?_,hd,
      price_get Pay.fee hs.order hl hi hw,?_⟩
  · unfold Dir.project
    rw [ha,hb,k.side.eval_scaled]
  intro u z
  have hj := hv'.local_ok hg hh u z
  unfold localTerm at hj
  unfold lineW
  simp only [List.get_eq_getElem] at hj
  linarith only [hj]

theorem Fields.local_tail (hs : Fields L Y A B C) (hc : List.IsChain (Checked Q) L)
    (hv : ∀ q ∈ Q, ValidBasis q) {s : Slope} {G : List Guard} {P : List Cap} {k : ℕ}
    (hg : assured k L G = true) (hp : s.caps L G P = true)
    {m : ℝ} (hm : 0 ≤ m) (hr : m ≤ 2/5 ∨ 10000000 ≤ m) :
    Supports Y (s.dir.project A B) C (fun _ => 0) (fun _ => 0)
      (fun t => priceLine Cap.fee L P t * m^2) 0 (2*m) (s.mu*(radRoot m)^3) k := by
  intro t ht
  obtain ⟨i,hi,hw,ha,hb,hd⟩ := hs.cover t ht
  have hv' := (hc.getElem i hi).vertex hw (fun q hq => (hv q hq).1) (blank k s.dir)
  simp only [blank,lin] at hv'
  have he := align_g hg
  have gl := he.length_eq
  have pl := (Slope.align hp).2.1
  have hj := he.get (Nat.lt_of_succ_lt hi) (by omega)
  have hk := he.get hi (by omega)
  have hu := Slope.at_node hp (Nat.lt_of_succ_lt hi) (by omega) (by omega)
  have hy := Slope.at_node hp hi (by omega) (by omega)
  let pay := mix (leftW L[i].z L[i+1].z t) (rightW L[i].z L[i+1].z t)
    (P[i]'(by omega)).bill (P[i+1]'(by omega)).bill
  refine ⟨s.dir.proj (pull t (arc L[i].z L[i+1].z t L[i].r1 L[i+1].r1))
    (pull t (arc L[i].z L[i+1].z t L[i].r2 L[i+1].r2)),_,pay*m^2,?_,hd,?_,?_⟩
  · unfold Dir.project
    rw [ha,hb,s.dir.eval_scaled]
  · dsimp only
    rw [price_get Cap.fee hs.order pl hi hw]
    unfold lineW Cap.fee pay mix Rank.blend
    ring
  intro u z
  simp only [zero_mul,zero_div,sub_zero,add_zero,mul_zero]
  exact tail_pair (s:=s) hv' hj hk hu hy hm hr u z

theorem Fields.ledger (r : Grid ι) (m : ι → Mix) (hm : r.Balanced m) {b : ℝ}
    (hs : Fields L (signal r m b) A B C) (hc : List.IsChain (Checked Q) L)
    (hv : ∀ q ∈ Q, ValidBasis q) (hz : prodI ell (cent (signal r m b)) = 0)
    (hn : liability r m ≤ 0) :
    Ledger L (unit.mass A) (unit.mass B) (account r m (signal r m b) C) := by
  constructor
  · intro k G s P hk hg hp ha x hx hr
    have ht := (hs.local_tail hc hv hg hp hx hr).total r m hm Adjoints.none
      (hs.ig s.dir) hs.ic ((price_int Cap.fee L P).mul_const (x^2)) hz hn (by exact_mod_cast hk)
    have he : unit.mass (fun t => priceLine Cap.fee L P t*x^2) =
        unit.mass (priceLine Cap.fee L P)*x^2 := integral_mul_const _ _
    rw [hs.project s.dir,he] at ht
    exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_right (Slope.budget hs.order ha)
      (sq_nonneg x)) _)
  intro k P hp ha
  have hk : 1 ≤ k.mult := of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
  have ht := (hs.local_span hc hv hp).total r m hm (linear_ok hv _) (hs.ig _) hs.ic
    (price_int _ _ _) hz hn (by exact_mod_cast hk)
  rw [hs.project] at ht
  exact ht.trans (add_le_add_left (Ticket.budget hs.order ha) _)

end Impact.Rank
