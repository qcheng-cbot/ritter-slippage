import Impact.Phase.Remainder
/-! A local comparison principle for arbitrary (possibly fractional)
shares. The only input from the control problem is the inequality below
and the second difference estimates for its remainder. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize
open Relax hiding cut reflect

structure Control (p : ℝ → ℝ) (c r D : ℝ) (B : ℝ → ℝ → ℝ) : Prop where
  val : Relax.Field 1 p
  radius : 0 < r
  inside : win c r ⊆ unit.dom
  pos : 0 < D
  borel : ∀ h, 0 < h → h ≤ r/4 → h ≤ 1 → Relax.Field D (B h)
  off : ∀ h t, cut c r t = 0 → B h t = 0
  two : ∀ h, 0 < h → h ≤ r/4 → h ≤ 1 → ∀ t ∈ win c r, Two B h t D
  test : ∀ h, 0 < h → h ≤ r/4 → ∀ᵐ t : ℝ,
    diff p h t * (cut c r t * diff (Moving.even (localize p c r)) h t - B h t) ≤
      D*h^(3/2:ℝ)*changes p c r h t

variable {m : ℝ → Mix} {p v a b : ℝ → ℝ} {L c R r d l M K V t h D : ℝ}

theorem Patch.slice (w : Patch m a b L c R d l M K) (hr : 0 < r) (hr' : r ≤ R) : Slice c r d :=
  ⟨hr,w.margin,fun _ ht => w.inside _ (win_mono (by linarith) ht)⟩

theorem Patch.roots (w : Patch m a b L c R d l M K) (hr : 0 < r) (hr' : r ≤ R) :
    Local (share m) (Z m) a b c r l M K M := by
  refine ⟨w.p,w.z,w.plus,w.minus,hr,?_⟩
  filter_upwards [w.ok] with t ht
  intro he
  exact (ht (win_mono (by linarith : r ≤ 2*R) (outside hr he))).repr.1

theorem Patch.rates (w : Patch m a b L c R d l M K) (hr : 0 < r) (hr' : r ≤ R) :
    Local (share m) (X m) (squareOf a) (squareOf b) c r (l^2) (M^2) (2*M*K) M := by
  refine ⟨w.p,w.x,w.plus.square,w.minus.square,hr,?_⟩
  filter_upwards [w.ok] with t ht
  intro he
  exact (ht (win_mono (by linarith : r ≤ 2*R) (outside hr he))).repr.2

theorem Two.add {B C : ℝ → ℝ → ℝ} {E F : ℝ} (hb : Two B h t D)
    (hc : Two C h t E) (hh : 0 < h) (hf : D+E ≤ F) :
    Two (fun k u => B k u+C k u) h t F := by
  have hi := mul_le_mul_of_nonneg_right hf (show 0 ≤ h^(3/2:ℝ) by positivity)
  constructor
  · dsimp only
    rw [abs_le]
    have hp := abs_le.mp hb.fst;have hq := abs_le.mp hc.fst
    constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2,hi]
  dsimp only
  rw [abs_le]
  have hp := abs_le.mp hb.snd;have hq := abs_le.mp hc.snd
  constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2,hi]

def uniformCost (l M : ℝ) := 3+(1/l)*(3*M)+(3+(1/l^2)*(3*M))

theorem Patch.control (w : Patch m a b L c R d l M K) (hr : 0 < r) (hr' : r ≤ R) :
    ∃ D B, Control (share m) c r D B := by
  have s := w.slice hr hr'
  have e := w.roots hr hr'
  have f := w.rates hr hr'
  let hz := part past (share m) (Z m) a b c r
  let hx := part future (share m) (X m) (squareOf a) (squareOf b) c r
  let D := max (crossCost l M K) (max (uniformCost l M)
    (errCost r l M K M d + errCost r (l^2) (M^2) (2*M*K) M d))
  have h0 : crossCost l M K ≤ D := le_max_left _ _
  have h1 : uniformCost l M ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : errCost r l M K M d + errCost r (l^2) (M^2) (2*M*K) M d ≤ D :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h3 := (crossCost_pos w.plus.low w.plus.high w.plus.pos).trans_le h0
  refine ⟨D,fun h t => hz h t+hx h t,w.p,hr,s.sub,h3,?_,?_,?_,?_⟩
  · intro h hh hu hv
    refine ⟨(e.part_meas respPast _).add (f.part_meas respFuture _),fun t => ?_⟩
    exact (abs_add_le _ _).trans ((add_le_add (e.part_bound respPast s hh (by linarith) hv t)
      (f.part_bound respFuture s hh (by linarith) hv t)).trans h1)
  · intro h t ht
    simp only [hz,hx,part_zero _ _ _ _ _ _ ht,zero_add]
  · intro h hh hu hv t ht
    exact (e.two respPast s ht hh (by linarith) hv).add
      (f.two respFuture s ht hh (by linarith) hv) hh h2
  intro h hh hu
  filter_upwards [w.test_ae hr hr' hh (by linarith)] with t ht
  have he : cut c r t*diff (Moving.even (localize (share m) c r)) h t -
      (hz h t+hx h t) = Phase.test a b (X m) (Z m) c r h t := by
    have hg : Nice (localize (share m) c r) := ⟨_,locField w.p _ _⟩
    simp only [hz,hx,part,Phase.test,diff,parts hg];ring
  rw [he]
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (by positivity))
    (changes_nn _ _ _ _ _))

end Impact.Phase

