import Slippage.Model

/- 07  Impact.Grid -/
section
noncomputable section
open Set MeasureTheory
namespace Impact

namespace Tiles
variable {c : Cell} {n : ℕ}

theorem cut_mono {x : ℕ → ℝ} (hx : ∀ i < n, x i < x (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hx _ (by omega)).le

def chain (c : Cell) (n : ℕ) (x : ℕ → ℝ) (l : x 0 = c.a) (r : x n = c.b)
    (hx : ∀ i < n, x i < x (i+1)) : Tiles c (Fin n) where
  cell i := ⟨x i, x (i+1), hx i i.isLt⟩
  inside i y hy := by
    rcases hy with ⟨hy, zy⟩
    exact ⟨lt_of_le_of_lt ((le_of_eq l.symm).trans
      (cut_mono hx (Nat.zero_le i.val) i.isLt.le)) hy,
      zy.trans ((cut_mono hx (Nat.succ_le_of_lt i.isLt) le_rfl).trans_eq r)⟩
  cover y hy := by
    have h : ∃ j : ℕ, y ≤ x j := ⟨n, r.symm ▸ hy.2⟩
    let j := Nat.find h
    have hj : y ≤ x j := Nat.find_spec h
    have pos : j ≠ 0 := by
      intro e
      rw [e, l] at hj
      exact hy.1.not_ge hj
    have hn : j ≤ n := Nat.find_min' h (r.symm ▸ hy.2)
    let i : Fin n := ⟨j-1, by omega⟩
    have upper : y ≤ x (i.val+1) := by
      rw [show i.val+1 = j from Nat.sub_add_cancel (by omega)]
      exact hj
    have lower : x i < y := lt_of_not_ge (Nat.find_min h (show i.val < j by dsimp [i]; omega))
    refine ⟨i, ⟨lower,upper⟩, ?_⟩
    intro k hk
    change x k.val < y ∧ y ≤ x (k.val+1) at hk
    apply Fin.ext
    rcases lt_trichotomy k.val i.val with hki|he|hik
    · exact (lower.not_ge (hk.2.trans (cut_mono hx hki i.isLt.le))).elim
    · exact he
    · exact (hk.1.not_ge (upper.trans (cut_mono hx hik k.isLt.le))).elim

def uniform (c : Cell) (n : ℕ) (hn : 0 < n) : Tiles c (Fin n) :=
  chain c n (fun k => c.a + k * (c.len / n)) (by simp)
    (by have hh : (0:ℝ) < n := by exact_mod_cast hn
        dsimp only; rw [mul_div_cancel₀ _ hh.ne', Cell.len]; ring)
    (by
      intro i _
      have hh := div_pos c.pos (show (0:ℝ) < n by exact_mod_cast hn)
      push_cast
      linarith)

theorem uniform_len (c : Cell) (hn : 0 < n) (i : Fin n) :
    ((uniform c n hn).cell i).len = c.len / n := by
  simp only [Cell.len,uniform,chain]
  push_cast
  ring

end Tiles
end Impact
end
end

/- 08  Impact.Mixture -/
section
/-!
Local time sharing. A side trades at unsigned speed z² over fraction d.
The two sides may leave some of the cell idle.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


structure Side where
  d : ℝ
  z : ℝ
  dn : 0 ≤ d
  zn : 0 ≤ z

namespace Side

def p (w : Side) := w.d * w.z ^ 2
def q (w : Side) := w.d * w.z
def e (w : Side) := w.d * w.z ^ 4

theorem pn (w : Side) : 0 ≤ w.p := mul_nonneg w.dn (sq_nonneg _)
theorem qn (w : Side) : 0 ≤ w.q := mul_nonneg w.dn w.zn
theorem en (w : Side) : 0 ≤ w.e := mul_nonneg w.dn (by positivity)
theorem q_sq (w : Side) : w.q ^ 2 = w.d * w.p := by unfold p q; ring
theorem p_sq (w : Side) : w.p ^ 2 = w.d * w.e := by unfold p e; ring

def mul (w : Side) (z : ℝ) (hz : 0 ≤ z) : Side := ⟨w.d, z*w.z, w.dn, mul_nonneg hz w.zn⟩

end Side

structure Mix where
  buy : Side
  sell : Side
  space : buy.d + sell.d ≤ 1

namespace Mix

def x (w : Mix) := w.buy.p - w.sell.p
def z (w : Mix) := w.buy.q - w.sell.q
def a (w : Mix) := w.buy.e + w.sell.e
def b (w : Mix) := w.buy.p + w.sell.p
def cost (w : Mix) := w.a + w.b

theorem an (w : Mix) : 0 ≤ w.a := add_nonneg w.buy.en w.sell.en
theorem bn (w : Mix) : 0 ≤ w.b := add_nonneg w.buy.pn w.sell.pn
theorem cn (w : Mix) : 0 ≤ w.cost := add_nonneg w.an w.bn

theorem buy_le (w : Mix) : w.buy.d ≤ 1 := by linarith [w.space,w.sell.dn]
theorem sell_le (w : Mix) : w.sell.d ≤ 1 := by linarith [w.space,w.buy.dn]

def mul (w : Mix) (k : ℝ) (hk : 0 ≤ k) : Mix :=
  ⟨w.buy.mul k hk, w.sell.mul k hk, w.space⟩

end Mix

namespace Tiles
variable {ι κ : Type} [Fintype ι] [Fintype κ] (p : Grid ι) (w : ι → Mix)

def Balanced := ∑ i, (p.cell i).len * (w i).x = 0
def J := p.mat (fun i => (w i).x) (fun i => (w i).z)
def A := ∑ i, (p.cell i).len * (w i).a
def B := ∑ i, (p.cell i).len * (w i).b
def D := ∑ i, (p.cell i).len * (w i).cost

theorem D_eq : p.D w = p.A w + p.B w := by
  simp only [D,A,B,Mix.cost,mul_add,Finset.sum_add_distrib]
theorem A_nn : 0 ≤ p.A w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p.cell i).pos.le (w i).an
theorem B_nn : 0 ≤ p.B w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p.cell i).pos.le (w i).bn
theorem D_nn : 0 ≤ p.D w := by rw [D_eq]; exact add_nonneg (p.A_nn w) (p.B_nn w)

theorem mat_mul (X Y : ι → ℝ) (a b : ℝ) :
    p.mat (fun i => a * X i) (fun j => b * Y j) = a * b * p.mat X Y := by
  simp only [mat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sum_bind (q : ∀ i, Tiles (p.cell i) κ) (x : ι → ℝ) :
    ∑ k, ((p.bind q).cell k).len * x k.1 = ∑ i, (p.cell i).len * x i := by
  rw [Fintype.sum_prod_type]
  simp only [bind, ← Finset.sum_mul, sum_len]

theorem mat_bind (q : ∀ i, Tiles (p.cell i) κ) (X Y : ι → ℝ) :
    (p.bind q).mat (fun k => X k.1) (fun k => Y k.1) = p.mat X Y := by
  simp only [mat, Fintype.sum_prod_type, bind]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_W_right, sum_W_left]

theorem balanced_mul (k : ℝ) (hk : 0 ≤ k) (hw : p.Balanced w) :
    p.Balanced (fun i => (w i).mul k hk) := by
  unfold Balanced at *
  rw [← mul_zero (k ^ 2), ← hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Mix.x,Mix.mul,Side.p,Side.mul]
  ring

theorem A_mul (k : ℝ) (hk : 0 ≤ k) :
    p.A (fun i => (w i).mul k hk) = k^4 * p.A w := by
  unfold A
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Mix.a,Mix.mul,Side.e,Side.mul]
  ring

theorem B_mul (k : ℝ) (hk : 0 ≤ k) :
    p.B (fun i => (w i).mul k hk) = k^2 * p.B w := by
  unfold B
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Mix.b,Mix.mul,Side.p,Side.mul]
  ring

theorem J_mul (k : ℝ) (hk : 0 ≤ k) :
    p.J (fun i => (w i).mul k hk) = k^3 * p.J w := by
  have hx : (fun i => ((w i).mul k hk).x) = (fun i => k^2 * (w i).x) := by
    ext i
    simp only [Mix.x,Mix.mul,Side.p,Side.mul]
    ring
  have hz : (fun i => ((w i).mul k hk).z) = (fun i => k * (w i).z) := by
    ext i
    simp only [Mix.z,Mix.mul,Side.q,Side.mul]
    ring
  unfold J
  rw [hx,hz,mat_mul, ← pow_succ]

end Tiles
end Impact
end
end

/- 09  Impact.Pulse -/
section
/-!
A continuous time-sharing profile. Both signs use the very same shape.
Zero durations are allowed. All moments carry a common shape factor.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


def cap (r t : ℝ) := max 0 (min 1 (min (t/r) ((1-t)/r)))
def shape (k : ℕ) (r : ℝ) := unit.mass fun t => cap r t ^ k

@[fun_prop] theorem cap_cont (r : ℝ) : Continuous (cap r) := by unfold cap; fun_prop

theorem cap_nn (r t : ℝ) : 0 ≤ cap r t := le_max_left _ _
theorem cap_le (r t : ℝ) : cap r t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem shape_nn (k : ℕ) (r : ℝ) : 0 ≤ shape k r :=
  unit.mass_nn fun t _ => pow_nonneg (cap_nn r t) _

theorem shape_le (k : ℕ) (r : ℝ) : shape k r ≤ 1 := by
  have he := unit.mass_mono ((cap_cont r).pow k) (g:=fun _ => 1) continuous_const
    (fun t _ => pow_le_one₀ (cap_nn r t) (cap_le r t))
  rwa [unit.mass_const,unit_len,mul_one] at he

theorem cap_zero {r t : ℝ} (hr : 0 < r) (ht : t ≤ 0 ∨ 1 ≤ t) : cap r t = 0 := by
  apply max_eq_left
  apply le_trans (min_le_right _ _)
  rcases ht with ht|ht
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg ht hr.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hr.le)

theorem cap_one {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioc r (1-r)) : cap r t = 1 := by
  have h : 1 ≤ min (t/r) ((1-t)/r) :=
    le_min ((one_le_div hr).2 ht.1.le) ((one_le_div hr).2 (by linarith [ht.2]))
  rw [cap,min_eq_left h,max_eq_right zero_le_one]

theorem shape_lower (k : ℕ) {r : ℝ} (hr : 0 < r) : 1-2*r ≤ shape k r := by
  have hsub : Ioc r (1-r) ⊆ unit.dom := Ioc_subset_Ioc hr.le (sub_le_self _ hr.le)
  have hm := setIntegral_mono_set (s:= Ioc r (1-r)) (unit.intg ((cap_cont r).pow k))
    (Filter.Eventually.of_forall (fun t => pow_nonneg (cap_nn r t) k))
    (Filter.Eventually.of_forall hsub)
  have hc : EqOn (fun t => cap r t ^ k) (fun _ => 1) (Ioc r (1-r)) := by
    exact fun _ ht => by simp only [cap_one hr ht,one_pow]
  rw [setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, Real.volume_real_Ioc,
    smul_eq_mul,mul_one] at hm
  exact (show 1-2*r ≤ max (1-r-r) 0 by linarith [le_max_left (1-r-r) (0:ℝ)]).trans hm

def pulse (r a : ℝ) (c : Cell) (w : Side) (t : ℝ) :=
  w.z * cap r ((t-a)/(c.len * w.d))

@[fun_prop] theorem pulse_cont (r a : ℝ) (c : Cell) (w : Side) : Continuous (pulse r a c w) := by
  unfold pulse
  fun_prop

theorem pulse_nn (r a : ℝ) (c : Cell) (w : Side) (t : ℝ) :
    0 ≤ pulse r a c w t := mul_nonneg w.zn (cap_nn _ _)

theorem pulse_zero {r a : ℝ} {c : Cell} {w : Side} {t : ℝ} (hr : 0 < r)
    (ht : t ∉ Ioc a (a+c.len*w.d)) : pulse r a c w t = 0 := by
  unfold pulse
  rw [cap_zero hr, mul_zero]
  have hd := mul_nonneg c.pos.le w.dn
  rcases hd.eq_or_lt with he|he
  · rw [← he, div_zero]
    exact Or.inl le_rfl
  by_cases h : t ≤ a
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd)
  · have h' : ¬t ≤ a+c.len*w.d := fun h' => ht ⟨lt_of_not_ge h,h'⟩
    exact Or.inr ((one_le_div he).2 (by linarith))

theorem pulse_moment {r : ℝ} (hr : 0 < r) (c : Cell) (w : Side) (a : ℝ)
    (ha : c.a ≤ a) (hb : a + c.len*w.d ≤ c.b) (k : ℕ) (hk : k ≠ 0) :
    c.mass (fun t => pulse r a c w t ^ k) = c.len * (w.d * w.z ^ k) * shape k r := by
  let D := c.len * w.d
  have hn : 0 ≤ D := mul_nonneg c.pos.le w.dn
  have hs : Ioc a (a+D) ⊆ c.dom := Ioc_subset_Ioc ha hb
  let f := fun t => pulse r a c w t ^ k
  have h0 : ∀ t ∉ Ioc a (a+D), f t = 0 := fun t ht => by
    unfold f
    rw [pulse_zero hr ht,zero_pow hk]
  have he : c.mass f = ∫ t in a..(a+D), f t := by
    rw [Cell.mass,intervalIntegral.integral_of_le (le_add_of_nonneg_right hn),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => h0 t (mt (@hs t) ht)),
      setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  change c.mass f = _
  rw [he, ← mul_assoc, show c.len * w.d = D from rfl]
  rcases hn.eq_or_lt with hd|hd
  · rw [← hd,add_zero,intervalIntegral.integral_same,zero_mul,zero_mul]
  simp only [f,pulse, mul_pow,show c.len * w.d = D from rfl]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => cap r (x/D) ^ k) a,
    intervalIntegral.integral_comp_div (fun x => cap r x ^ k) hd.ne', sub_self,
    add_sub_cancel_left, zero_div,div_self hd.ne',smul_eq_mul, shape,unit.mass_eq]
  change w.z ^ k * (D * ∫ x in (0:ℝ)..1, cap r x ^ k) =
    D * w.z ^ k * ∫ x in (0:ℝ)..1, cap r x ^ k
  ring

end Impact
end
end

/- 10  Impact.Realization -/
section
/-!
Realizing a prescribed pair of local moments by an exactly balanced
continuous path, up to common factors tending to one.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


theorem pulse_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x = 0 ∨ y = 0) :
    root (x^2-y^2) = x-y ∧ |x^2-y^2| = x^2+y^2 ∧ (x^2-y^2)^2 = x^4+y^4 := by
  rcases h with rfl|rfl
  · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_sub,zero_add]
    rw [root_neg (neg_nonpos.mpr (sq_nonneg _)),neg_neg,Real.sqrt_sq hy,
      abs_neg, abs_of_nonneg (sq_nonneg _)]
    refine ⟨rfl,rfl,?_⟩
    ring
  · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,add_zero]
    rw [root_pos (sq_nonneg _),Real.sqrt_sq hx, abs_of_nonneg (sq_nonneg _)]
    refine ⟨rfl,rfl,?_⟩
    ring

def localRate (r : ℝ) (c : Cell) (w : Mix) : ℝ → ℝ :=
  fun t => (pulse r c.a c w.buy t)^2 - (pulse r (c.a + c.len*w.buy.d) c w.sell t)^2

theorem local_rate {r : ℝ} (hr : 0 < r) (c : Cell) (w : Mix) :
    let v := localRate r c w
    Continuous v ∧ (∀ t ∉ c.dom, v t = 0) ∧
      c.mass v = c.len * (shape 2 r * w.x) ∧
      c.mass (fun t => root (v t)) = c.len * (shape 1 r * w.z) ∧
      c.mass (fun t => v t ^ 2) + c.mass (fun t => |v t|) ≤ c.len * w.cost ∧
      ∀ t, |v t| ≤ w.buy.z^2 + w.sell.z^2 := by
  dsimp only
  let m := c.a + c.len*w.buy.d
  have hm : c.a ≤ m := le_add_of_nonneg_right (mul_nonneg c.pos.le w.buy.dn)
  have hend : m+c.len*w.sell.d ≤ c.b := by
    have h := mul_le_mul_of_nonneg_left w.space c.pos.le
    unfold m
    linarith [show c.len = c.b - c.a from rfl]
  have hm' : m ≤ c.b := (le_add_of_nonneg_right (mul_nonneg c.pos.le w.sell.dn)).trans hend
  let x := pulse r c.a c w.buy
  let y := pulse r m c w.sell
  rw [show localRate r c w = (fun t => x t ^ 2 - y t ^ 2) from rfl]
  have hx : Continuous x := pulse_cont _ _ _ _
  have hy : Continuous y := pulse_cont _ _ _ _
  have mx : ∀ k : ℕ, k ≠ 0 → c.mass (fun t => x t ^ k) =
      c.len * (w.buy.d * w.buy.z ^ k) * shape k r := pulse_moment hr c w.buy _ le_rfl hm'
  have my : ∀ k : ℕ, k ≠ 0 → c.mass (fun t => y t ^ k) =
      c.len * (w.sell.d * w.sell.z ^ k) * shape k r := pulse_moment hr c w.sell _ hm hend
  have hxy : ∀ t, x t = 0 ∨ y t = 0 := by
    intro t
    by_cases h : t ≤ m
    · exact Or.inr (pulse_zero hr (fun hh => hh.1.not_ge h))
    · exact Or.inl (pulse_zero hr (fun hh => h hh.2))
  have step := fun t => pulse_pair (pulse_nn _ _ _ _ _) (pulse_nn _ _ _ _ _) (hxy t)
  refine ⟨by fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hz : x t = 0 := pulse_zero hr (fun hh => ht ((Ioc_subset_Ioc le_rfl hm' : Ioc c.a m ⊆ c.dom) hh))
    have hw : y t = 0 := pulse_zero hr (fun hh => ht ((Ioc_subset_Ioc hm hend :
      Ioc m (m+c.len*w.sell.d) ⊆ c.dom) hh))
    simp [hz,hw]
  · rw [c.mass_sub (hx.pow 2) (hy.pow 2),mx 2 (by decide),my 2 (by decide), Mix.x, Side.p, Side.p]
    ring
  · have he := c.mass_congr (f:= fun t => root (x t ^ 2 - y t ^ 2))
      (g:=fun t => x t ^ 1 - y t ^ 1) (fun t _ => by simp only [pow_one]; exact (step t).1)
    rw [he,c.mass_sub (hx.pow 1) (hy.pow 1),mx 1 (by decide),my 1 (by decide),
      Mix.z,Side.q,Side.q]
    ring
  · have h4 := c.mass_congr (f:= fun t => (x t ^ 2 - y t ^ 2)^2)
      (g:=fun t => x t ^ 4 + y t ^ 4) (fun t _ => (step t).2.2)
    have h2 := c.mass_congr (f:= fun t => |x t ^ 2 - y t ^ 2|)
      (g:=fun t => x t ^ 2 + y t ^ 2) (fun t _ => (step t).2.1)
    rw [h4,h2,c.mass_add (hx.pow 4) (hy.pow 4),c.mass_add (hx.pow 2) (hy.pow 2),
      mx 4 (by decide),my 4 (by decide),mx 2 (by decide),my 2 (by decide),Mix.cost,mul_add]
    apply add_le_add
    · rw [← add_mul, ← mul_add]
      exact mul_le_of_le_one_right (mul_nonneg c.pos.le w.an) (shape_le _ _)
    · rw [← add_mul, ← mul_add]
      exact mul_le_of_le_one_right (mul_nonneg c.pos.le w.bn) (shape_le _ _)

  · intro t
    rw [(step t).2.1]
    exact add_le_add
      (pow_le_pow_left₀ (pulse_nn _ _ _ _ _)
        (mul_le_of_le_one_right w.buy.zn (cap_le _ _)) 2)
      (pow_le_pow_left₀ (pulse_nn _ _ _ _ _)
        (mul_le_of_le_one_right w.sell.zn (cap_le _ _)) 2)

theorem local_path {r : ℝ} (hr : 0 < r) (c : Cell) (w : Mix) :
    ∃ v : ℝ → ℝ, Continuous v ∧ (∀ t ∉ c.dom, v t = 0) ∧
      c.mass v = c.len * (shape 2 r * w.x) ∧
      c.mass (fun t => root (v t)) = c.len * (shape 1 r * w.z) ∧
      c.mass (fun t => v t ^ 2) + c.mass (fun t => |v t|) ≤ c.len * w.cost ∧
      ∀ t, |v t| ≤ w.buy.z^2 + w.sell.z^2 := by
  exact ⟨localRate r c w, local_rate hr c w⟩

namespace Tiles
variable {ι : Type} [Fintype ι] (p : Grid ι) (w : ι → Mix)

def play (r : ℝ) (t : ℝ) := ∑ i, localRate r (p.cell i) (w i) t

theorem play_spec (hw : p.Balanced w) {r : ℝ} (hr : 0 < r) :
    let v := p.play w r
    Round v ∧ expense v ≤ p.D w ∧
      (∀ i, (p.cell i).mass v = (p.cell i).len * (shape 2 r * (w i).x)) ∧
      ∀ i, (p.cell i).mass (fun t => root (v t)) = (p.cell i).len * (shape 1 r * (w i).z) := by
  classical
  let f := fun i => localRate r (p.cell i) (w i)
  have hf := fun i => local_rate hr (p.cell i) (w i)
  let v := p.play w r
  have hv : Continuous v := continuous_finset_sum _ (fun i _ => (hf i).1)
  have he : ∀ i, EqOn v (f i) (p.cell i).dom := by
    intro i t ht
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro j _ hji
    exact (hf j).2.1 t (fun h => hji ((p.cover t (p.inside i ht)).unique h ht))
  have hm : ∀ i, (p.cell i).mass v = (p.cell i).len * (shape 2 r * (w i).x) :=
    fun i => ((p.cell i).mass_congr (fun _ ht => he i ht)).trans (hf i).2.2.1
  refine ⟨⟨hv,?_⟩,?_,hm,?_⟩
  · rw [← p.sum_mass v (unit.intg hv)]
    simp_rw [hm,mul_left_comm (Cell.len _) (shape 2 r)]
    rw [← Finset.mul_sum,show ∑ i, (p.cell i).len * (w i).x = 0 from hw, mul_zero]
  · rw [expense,← p.sum_mass _ (unit.intg (hv.pow 2)),← p.sum_mass _ (unit.intg hv.abs),
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [(p.cell i).mass_congr (f:=fun t => v t ^ 2) (g:=fun t => f i t ^ 2)
        (fun _ ht => congrArg (· ^ 2) (he i ht)),
      (p.cell i).mass_congr (f:=fun t => |v t|) (g:=fun t => |f i t|)
        (fun _ ht => congrArg abs (he i ht))]
    exact (hf i).2.2.2.2.1
  · intro i
    exact ((p.cell i).mass_congr (g:=fun t => root (f i t)) (fun _ ht =>
      congrArg root (he i ht))).trans (hf i).2.2.2.1

theorem continuous_path (hw : p.Balanced w) {r : ℝ} (hr : 0 < r) :
    ∃ v, Round v ∧ expense v ≤ p.D w ∧
      (∀ i, (p.cell i).mass v = (p.cell i).len * (shape 2 r * (w i).x)) ∧
      ∀ i, (p.cell i).mass (fun t => root (v t)) = (p.cell i).len * (shape 1 r * (w i).z) := by
  exact ⟨p.play w r, p.play_spec w hw hr⟩

/-- Split every cell into n equal subcells. Use the same ramp on each active slot. -/
def playback (r : ℝ) (n : ℕ) (hn : 0 < n) : ℝ → ℝ :=
  (p.bind (fun i => uniform (p.cell i) n hn)).play (fun k => w k.1) r

theorem playback_spec {h : ℝ} (hp : p.Mesh h) (hw : p.Balanced w) {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 0 < n) :
    let v := p.playback w r n hn
    Round v ∧ expense v ≤ p.D w ∧
      |impact v - shape 2 r * shape 1 r * p.J w| ≤ F (2*(h/(n:ℝ))) * p.D w := by
  let q := fun i => uniform (p.cell i) n hn
  let u := fun k : ι × Fin n => w k.1
  have hu : (p.bind q).Balanced u := by
    unfold Balanced
    exact (p.sum_bind q (fun i => (w i).x)).trans hw
  have hd : (p.bind q).D u = p.D w := p.sum_bind q (fun i => (w i).cost)
  have hj : (p.bind q).J u = p.J w := p.mat_bind q (fun i => (w i).x) (fun i => (w i).z)
  have hmesh : (p.bind q).Mesh (h/(n:ℝ)) := by
    intro k
    change ((uniform (p.cell k.1) n hn).cell k.2).len ≤ _
    rw [uniform_len]
    exact div_le_div_of_nonneg_right (hp _) (by positivity)
  obtain ⟨hv,he,hx,hz⟩ := (p.bind q).play_spec u hu hr
  rw [hd] at he
  refine ⟨hv,he,?_⟩
  have ht := coarse _ hmesh hv.1 _ _ hx hz
  rw [mat_mul, show (p.bind q).mat (fun i => (u i).x) (fun i => (u i).z) = p.J w from hj] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left he (F_nn _))

theorem recover (hw : p.Balanced w) {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 0 < n) :
    ∃ v, Round v ∧ expense v ≤ p.D w ∧
      |impact v - shape 2 r * shape 1 r * p.J w| ≤ F (2*(1/(n:ℝ))) * p.D w := by
  have hp : p.Mesh 1 := fun i => (p.len_le i).trans_eq unit_len
  exact ⟨p.playback w r n hn, p.playback_spec w hp hw hr n hn⟩

end Tiles
end Impact
end
end

/- 11  Impact.Compression -/
section
/-!
Moment compression by a single nonzero rate of either sign. The two
supporting polynomial inequalities are x(x-z)²(x+2z) ≥ 0 and (1-rx)² ≥ 0.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


namespace Cell
variable (c : Cell) {x v : ℝ → ℝ}

theorem moments_zero (hx : Continuous x) (h : ∀ t, 0 ≤ x t) :
    c.mass x = 0 ↔ c.mass (fun t => x t ^ 2) = 0 := by
  constructor
  · intro he
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact c.closed).exists_bound_of_continuousOn hx.continuousOn
    have hh := c.mass_mono (hx.pow 2) (continuous_const.mul hx : Continuous (fun t => C*x t))
      fun t ht => by
        rw [pow_two]
        apply mul_le_mul_of_nonneg_right _ (h t)
        exact (le_abs_self _).trans (hC t (c.sub ht))
    rw [c.mass_mul, he, mul_zero] at hh
    exact le_antisymm hh (c.mass_nn fun _ _ => sq_nonneg _)
  · intro he
    have hl := c.mean_sq hx (X:=c.mass x / c.len) (mul_div_cancel₀ _ c.pos.ne').symm
    rw [he] at hl
    by_contra hn
    exact (mul_pos c.pos (sq_pos_of_ne_zero (div_ne_zero hn c.pos.ne'))).not_ge hl

theorem fourth_bound (hx : Continuous x) (h : ∀ t, 0 ≤ x t)
    (z : ℝ) (hz : 0 ≤ z) :
    3 * z^2 * c.mass (fun t => x t^2) - 2 * z^3 * c.mass x ≤ c.mass (fun t => x t^4) := by
  rw [← c.mass_mul,← c.mass_mul,
    ← c.mass_sub (continuous_const.mul (hx.pow 2)) (continuous_const.mul hx)]
  apply c.mass_mono (by fun_prop) (by fun_prop)
  intro t _
  have hn := mul_nonneg (mul_nonneg (h t) (sq_nonneg (x t-z)))
    (add_nonneg (h t) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz))
  linarith

/-- One-side reduction. The last equality supplies an exact time budget
which is compatible with compression of the opposite side. -/
theorem one_side (hx : Continuous x) (h : ∀ t, 0 ≤ x t) :
    ∃ (w : Side) (r : ℝ), c.len * w.q = c.mass x ∧
      c.len * w.p = c.mass (fun t => x t ^ 2) ∧ c.len * w.e ≤ c.mass (fun t => x t ^ 4) ∧
      c.len * w.d = c.mass (fun t => 2 * r * x t - r^2 * x t^2) := by
  let Q := c.mass x
  let V := c.mass (fun t => x t ^ 2)
  have hq : 0 ≤ Q := c.mass_nn fun t _ => h t
  have hv : 0 ≤ V := c.mass_nn fun _ _ => sq_nonneg _
  have hl := c.pos
  by_cases eq : Q = 0
  · have ev : V = 0 := (c.moments_zero hx h).1 eq
    refine ⟨⟨0,0,le_rfl,le_rfl⟩,0,?_,?_,?_,?_⟩
    · change c.len * (0 * 0) = Q
      simp [eq]
    · change c.len * (0 * 0 ^ 2) = V
      simp [ev]
    · simp only [Side.e,zero_mul,mul_zero]
      exact c.mass_nn fun _ _ => by positivity
    · simp [Cell.mass_const]
  have ev : V ≠ 0 := mt (c.moments_zero hx h).2 eq
  let w : Side := ⟨Q^2 / V / c.len,V / Q,
    div_nonneg (div_nonneg (sq_nonneg _) hv) hl.le,div_nonneg hv hq⟩
  refine ⟨w, Q / V, ?_,?_,?_,?_⟩
  · change c.len * (Q^2 / V / c.len * (V / Q)) = Q
    field_simp
  · change c.len * (Q^2 / V / c.len * (V / Q)^2) = V
    field_simp
  · refine le_trans ?_ (c.fourth_bound hx h w.z w.zn)
    change c.len * (Q^2 / V / c.len * (V / Q)^4) ≤ 3 * (V/Q)^2 * V - 2 * (V/Q)^3 * Q
    apply le_of_eq
    field_simp
    ring
  · rw [c.mass_sub (continuous_const.mul hx) (continuous_const.mul (hx.pow 2)),
      c.mass_mul, c.mass_mul]
    change c.len * (Q^2 / V / c.len) = 2 * (Q/V) * Q - (Q/V)^2 * V
    field_simp
    ring

theorem fit (hv : Continuous v) :
    ∃ w : Mix, c.mass v = c.len * w.x ∧ c.mass (fun t => root (v t)) = c.len * w.z ∧
      c.len * w.a ≤ c.mass (fun t => v t ^ 2) ∧ c.len * w.b = c.mass (fun t => |v t|) := by
  let x := fun t => Real.sqrt (v t)
  let y := fun t => Real.sqrt (-v t)
  have hx : Continuous x := hv.sqrt
  have hy : Continuous y := hv.neg.sqrt
  obtain ⟨u,r,uq,up,ue,ud⟩ := c.one_side hx (fun _ => Real.sqrt_nonneg _)
  obtain ⟨w,s,wq,wp,we,wd⟩ := c.one_side hy (fun _ => Real.sqrt_nonneg _)
  have hxy : ∀ t, x t * y t = 0 := by
    intro t
    unfold x y
    rcases le_total 0 (v t) with h|h
    · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h),mul_zero]
    · rw [Real.sqrt_eq_zero_of_nonpos h,zero_mul]
  have space : u.d + w.d ≤ 1 := by
    apply le_of_mul_le_mul_left _ c.pos
    rw [mul_add, ud, wd, ← c.mass_add (by fun_prop) (by fun_prop), ← c.mass_const]
    apply c.mass_mono (by fun_prop) continuous_const
    intro t _
    nlinarith [sq_nonneg (1 - r * x t - s * y t),
      congrArg (fun z => 2*r*s*z) (hxy t)]
  have hm : ∀ t, x t ^ 2 - y t ^ 2 = v t ∧ x t ^ 2 + y t ^ 2 = |v t| ∧
      x t ^ 4 + y t ^ 4 = v t ^ 2 := by
    intro t
    unfold x y
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,pow_mul]
    rcases le_total 0 (v t) with h|h
    · rw [Real.sq_sqrt h,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h),abs_of_nonneg h]
      simp
    · rw [Real.sq_sqrt (neg_nonneg.mpr h), Real.sqrt_eq_zero_of_nonpos h,abs_of_nonpos h]
      simp
  refine ⟨⟨u,w,space⟩,?_,?_,?_,?_⟩
  · change c.mass v = c.len * (u.p - w.p)
    rw [mul_sub,up,wp,← c.mass_sub (hx.pow 2) (hy.pow 2)]
    exact c.mass_congr fun t _ => (hm t).1.symm
  · change c.mass (fun t => x t - y t) = c.len * (u.q - w.q)
    rw [mul_sub,uq,wq,c.mass_sub hx hy]
  · change c.len * (u.e + w.e) ≤ _
    rw [mul_add]
    apply (add_le_add ue we).trans_eq
    rw [← c.mass_add (hx.pow 4) (hy.pow 4)]
    exact c.mass_congr fun t _ => (hm t).2.2
  · change c.len * (u.p + w.p) = _
    rw [mul_add,up,wp,← c.mass_add (hx.pow 2) (hy.pow 2)]
    exact c.mass_congr fun t _ => (hm t).2.1
end Cell

theorem Tiles.compress {ι : Type} [Fintype ι] (p : Grid ι) {h : ℝ} (hp : p.Mesh h)
    {v : ℝ → ℝ} (hv : Round v) : ∃ w, p.Balanced w ∧ p.D w ≤ expense v ∧
      |impact v - p.J w| ≤ F (2*h) * expense v := by
  choose w hw using fun i => (p.cell i).fit hv.1
  refine ⟨w, ?_, ?_, coarse p hp hv.1 _ _ (fun i => (hw i).1) (fun i => (hw i).2.1)⟩
  · unfold Balanced
    simp_rw [← fun i => (hw i).1]
    exact (p.sum_mass _ (unit.intg hv.1)).trans hv.2
  · rw [D_eq,expense,← p.sum_mass _ (unit.intg (hv.1.pow 2)),← p.sum_mass _ (unit.intg hv.1.abs)]
    exact add_le_add (Finset.sum_le_sum fun i _ => (hw i).2.2.1)
      (Finset.sum_le_sum fun i _ => (hw i).2.2.2.le)

end Impact
end
end

/- 12  Impact.Threshold -/
section
/-!
Two-sided variational comparison. A finite table gives a lower bound
without loss. Conversely a bound on all mixtures on one mesh gives an
upper bound with an explicit mesh penalty.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

open Filter Topology

def step (n : ℕ) := 1 / ((n:ℝ)+1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem step_lim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem shape_lim (k : ℕ) : Tendsto (fun n => shape k (step n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g:=fun n => 1 - 2*step n) (h:=fun _ => 1) ?_ tendsto_const_nhds
    (fun n => shape_lower k (step_pos n)) (fun n => shape_le _ _)
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (step_lim.const_mul 2)

theorem F_lim : Tendsto (fun n => F (2*step n)) atTop (𝓝 0) := by
  have hh := (F_cont.tendsto _).comp (step_lim.const_mul 2)
  simpa only [mul_zero,F_zero le_rfl, Function.comp_def] using hh

variable {ι : Type} [Fintype ι] {s h : ℝ}

theorem Safe.table (hs : Safe s) (p : Grid ι) (w : ι → Mix) (hw : p.Balanced w) :
    0 ≤ p.J w + s * p.D w := by
  have hl : Tendsto (fun n => shape 2 (step n) * shape 1 (step n) * p.J w +
    F (2*step n) * p.D w + s * p.D w) atTop (𝓝 (p.J w + s * p.D w)) := by
    simpa only [one_mul,zero_mul,add_zero] using
      ((((shape_lim 2).mul (shape_lim 1)).mul_const (p.J w)).add
        (F_lim.mul_const (p.D w))).add_const (s * p.D w)
  apply ge_of_tendsto' hl
  intro n
  obtain ⟨v,hv,he,hm⟩ := p.recover w hw (step_pos n) (n+1) n.succ_pos
  rw [Nat.cast_add,Nat.cast_one] at hm
  unfold step at *
  have hm' := (abs_le.mp hm).2
  linarith only [hm',hs.2 v hv,mul_le_mul_of_nonneg_left he hs.1]

theorem Tiles.upper (p : Grid ι) (hp : p.Mesh h) (hs : 0 ≤ s)
    (H : ∀ w, p.Balanced w → 0 ≤ p.J w + s * p.D w) : Safe (s + F (2*h)) := by
  refine ⟨add_nonneg hs (F_nn _), fun v hv => ?_⟩
  obtain ⟨w,hw,he,hm⟩ := p.compress hp hv
  linarith only [H w hw, mul_le_mul_of_nonneg_left he hs, (abs_le.mp hm).1]

theorem unit_row_le {t : ℝ} (ht : t ∈ unit.dom) :
    unit.mass (fun u => G (t-u)) ≤ 4/3 := by
  rw [row]
  have he : F 1 = 4/3 := by simp [F,posPow]
  have h : t - unit.a ≤ 1 := by simpa [unit] using (show t ≤ 1 from ht.2)
  linarith [F_mono h, F_nn (t-unit.b)]

theorem unit_col_le {u : ℝ} (hu : u ∈ unit.dom) :
    unit.mass (fun t => G (t-u)) ≤ 4/3 := by
  rw [col]
  have he : F 1 = 4/3 := by simp [F,posPow]
  have h : unit.b - u ≤ 1 := sub_le_self _ (show 0 ≤ u from hu.1.le)
  linarith [F_mono h, F_nn (unit.a-u)]

theorem form_bound {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) :
    2 * |form unit unit x y| ≤ 4/3 * (unit.mass (fun t => x t ^ 2) +
      unit.mass (fun t => y t ^ 2)) := by
  have hh := res_abs unit unit 0 (fun _ _ _ _ => G_nn _) hx hy
  simp only [res,zero_mul,sub_zero] at hh
  refine hh.trans ?_
  rw [mul_add, form_eq _ _ (hx.pow 2) continuous_const,
    form_swap _ _ continuous_const (hy.pow 2)]
  simp only [mul_one]
  apply add_le_add
  · simpa only [zero_mul,sub_zero] using unit.bound_weight (hx.pow 2)
      (y:= fun t => unit.mass fun u => G (t-u)) (by simp only [row]; fun_prop)
      (fun _ => sq_nonneg _) 0 (4/3) (fun _ ht => by rw [sub_zero];exact unit_row_le ht)
  · simpa only [zero_mul,sub_zero] using unit.bound_weight (hy.pow 2)
      (y:= fun u => unit.mass fun t => G (t-u)) (by simp only [col]; fun_prop)
      (fun _ => sq_nonneg _) 0 (4/3) (fun _ hu => by rw [sub_zero];exact unit_col_le hu)

theorem basic_safe : Safe (2/3) := by
  refine ⟨by norm_num, fun v hv => ?_⟩
  have hh := form_bound hv.1 (y:=fun t => root (v t)) (by have := hv.1; fun_prop)
  simp only [root_sq] at hh
  change 2 * |impact v| ≤ 4/3 * expense v at hh
  linarith [neg_le_abs (impact v)]

def threshold : ℝ := sInf {s : ℝ | Safe s}

theorem threshold_le (hs : Safe s) : threshold ≤ s :=
  csInf_le (show BddBelow {s : ℝ | Safe s} from ⟨0,fun _ h => h.1⟩) hs

theorem below_threshold {t : ℝ} (h : ∀ s, Safe s → t ≤ s) : t ≤ threshold :=
  le_csInf (show {s : ℝ | Safe s}.Nonempty from ⟨_, basic_safe⟩) h

theorem threshold_nn : 0 ≤ threshold := below_threshold fun _ h => h.1
theorem threshold_basic : threshold ≤ 2/3 := threshold_le basic_safe

theorem threshold_safe : Safe threshold := by
  refine ⟨threshold_nn, fun v hv => ?_⟩
  rcases (expense_nn v).eq_or_lt with he|he
  · have hu := basic_safe.2 v hv
    rwa [← he,mul_zero,add_zero] at hu ⊢
  · have h : -impact v / expense v ≤ threshold := by
      apply below_threshold
      intro s hs
      exact (div_le_iff₀ he).2 (by linarith only [hs.2 v hv])
    linarith only [(div_le_iff₀ he).1 h]

theorem safe_iff (s : ℝ) : Safe s ↔ threshold ≤ s := by
  refine ⟨threshold_le, fun h => ⟨threshold_nn.trans h, fun v hv => ?_⟩⟩
  exact (threshold_safe.2 v hv).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right h (expense_nn v)) _)

theorem exact_cut (s : ℝ) : RitterSafe s ↔ threshold ≤ s :=
  (ritter_iff s).trans (safe_iff s)

theorem Tiles.lower (p : Grid ι) (w : ι → Mix) (hw : p.Balanced w)
    (hs : p.J w + s * p.D w < 0) : s < threshold := by
  by_contra! hh
  exact hs.not_ge (((safe_iff _).2 hh).table p w hw)

end Impact
end
end

