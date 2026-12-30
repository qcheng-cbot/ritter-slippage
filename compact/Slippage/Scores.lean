import Slippage.Descent

/- 18  Impact.Arithmetic -/
section
/-!
Computable rational approximations at a requested absolute precision.
The only root operation in the executable part is natural-number square root.
-/
open Set MeasureTheory
namespace Impact.Numeric

abbrev Eval := ℕ → ℚ

def const (q : ℚ) : Eval := fun _ => q
def add (f g : Eval) : Eval := fun p => f (2*p) + g (2*p)
def sub (f g : Eval) : Eval := fun p => f (2*p) - g (2*p)
def bound (f : Eval) : ℕ := ⌊|f 1|⌋₊ + 2
def mul (f g : Eval) : Eval := fun p =>
  let k := (bound f + bound g + 1)*p
  f k * g k

def iso (q : ℚ) (m : ℕ) : ℚ :=
  (Nat.sqrt ⌊(m:ℚ)^2 * max q 0⌋₊ : ℚ) / m
def rad (f : Eval) : Eval := fun p => iso (f ((2*p)^2)) (2*p)
def peak (f g : Eval) : Eval := fun p => max (f p) (g p)
def sum {ι : Type} [Fintype ι] (f : ι → Eval) : Eval :=
  fun p => ∑ i, f i ((Fintype.card ι + 1)*p)
def largest {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Eval) : Eval :=
  fun p => Finset.univ.sup' Finset.univ_nonempty (fun i => f i p)

def Good (f : Eval) (x : ℝ) : Prop := ∀ p : ℕ, 0 < p → |(f p:ℝ) - x| ≤ 1/(p:ℝ)

noncomputable section
variable {f g : Eval} {x y : ℝ}

theorem good_const (q : ℚ) : Good (const q) (q:ℝ) := by
  intro p hp
  simp only [const,sub_self,abs_zero]
  positivity

theorem Good.add (a : Good f x) (b : Good g y) : Good (add f g) (x+y) := by
  intro p hp
  have ha := abs_le.mp (a (2*p) (by omega))
  have hb := abs_le.mp (b (2*p) (by omega))
  simp only [Numeric.add,Rat.cast_add]
  push_cast at ha hb
  have he : 1/(2*(p:ℝ)) = 1/2 * (1/(p:ℝ)) := by ring
  rw [he] at ha hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Good.sub (a : Good f x) (b : Good g y) : Good (sub f g) (x-y) := by
  intro p hp
  have ha := abs_le.mp (a (2*p) (by omega))
  have hb := abs_le.mp (b (2*p) (by omega))
  simp only [Numeric.sub,Rat.cast_sub]
  push_cast at ha hb
  have he : 1/(2*(p:ℝ)) = 1/2 * (1/(p:ℝ)) := by ring
  rw [he] at ha hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Good.size (a : Good f x) : |x| ≤ (bound f:ℝ) := by
  have h1 : |(f 1:ℝ) - x| ≤ 1 := by simpa using a 1 (by decide)
  have hq : |(f 1:ℝ)| < (↑⌊|f 1|⌋₊ : ℝ) + 1 := by
    exact_mod_cast Nat.lt_floor_add_one |f 1|
  rw [bound]
  push_cast
  have hh := abs_sub_le x (f 1:ℝ) 0
  rw [sub_zero,sub_zero,abs_sub_comm x] at hh
  linarith

theorem Good.mul (a : Good f x) (b : Good g y) : Good (mul f g) (x*y) := by
  intro p hp
  let k := (bound f + bound g + 1)*p
  have hk : 0 < k := Nat.mul_pos (by omega) hp
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hd : |(f k:ℝ)| ≤ (bound f:ℝ) + 1 := by
    have hh := abs_sub_le (f k:ℝ) x 0
    rw [sub_zero, sub_zero] at hh
    linarith [a k hk,a.size,div_le_self zero_le_one hk']
  have hl := mul_le_mul hd (b k hk) (abs_nonneg _) (by positivity)
  have hr := mul_le_mul b.size (a k hk) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hl hr
  have hu : ((bound f:ℝ)+1) * (1/k) + (bound g:ℝ)*(1/k) = 1/(p:ℝ) := by
    rw [← add_mul,show (bound f:ℝ)+1+bound g = ((bound f + bound g + 1:ℕ):ℝ) by push_cast;ring]
    unfold k
    rw [Nat.cast_mul]
    have hh : (0:ℝ) < (↑(bound f + bound g + 1:ℕ):ℝ) := by positivity
    field_simp
  change |((f k*g k:ℚ):ℝ) - x*y| ≤ _
  rw [Rat.cast_mul,show (f k:ℝ)*g k - x*y = (f k:ℝ)*((g k:ℝ)-y) + y*((f k:ℝ)-x) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hl hr).trans_eq hu)

theorem Good.peak (a : Good f x) (b : Good g y) : Good (peak f g) (max x y) := by
  intro p hp
  simp only [Numeric.peak,Rat.cast_max]
  have ha := abs_le.mp (a p hp)
  have hb := abs_le.mp (b p hp)
  apply abs_le.mpr
  constructor
  · rw [le_sub_comm]
    exact max_le (by linarith [le_max_left (f p:ℝ) (g p:ℝ)])
      (by linarith [le_max_right (f p:ℝ) (g p:ℝ)])
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left x y]) (by linarith [le_max_right x y])

theorem Good.sum {ι : Type} [Fintype ι] {F : ι → Eval} {X : ι → ℝ}
    (a : ∀ i, Good (F i) (X i)) : Good (sum F) (∑ i, X i) := by
  intro p hp
  let k := (Fintype.card ι + 1)*p
  have hk : 0 < k := by unfold k; positivity
  rw [Numeric.sum,Rat.cast_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _ => a i _ hk)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold k
  push_cast
  field_simp
  linarith

theorem Good.largest {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → Eval} {X : ι → ℝ}
    (a : ∀ i, Good (F i) (X i)) :
    Good (largest F) (Finset.univ.sup' Finset.univ_nonempty X) := by
  intro p hp
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty X
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => F i p)
  have h1 : (F i p:ℝ) ≤ F j p := by
    have hh := Finset.le_sup' (fun i => F i p) (Finset.mem_univ i)
    rw [hj] at hh
    exact_mod_cast hh
  have h2 : X j ≤ X i := (Finset.le_sup' _ (Finset.mem_univ j)).trans_eq hi
  rw [Numeric.largest,hi,hj]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (a i p hp)).1],
    by linarith [(abs_le.mp (a j p hp)).2]⟩

end
end Impact.Numeric
end

/- 19  Impact.Radical -/
section
/-!
Certified extraction of roots from rational approximations.
-/
namespace Impact.Numeric
noncomputable section

theorem iso_range (q : ℚ) (m : ℕ) (hm : 0 < m) :
    let r := (iso q m:ℝ)
    0 ≤ r ∧ r^2 ≤ max (q:ℝ) 0 ∧ (q:ℝ) ≤ (r+1/m)^2 := by
  let y : ℚ := (m:ℚ)^2 * max q 0
  let z := Nat.sqrt ⌊y⌋₊
  have hy : 0 ≤ y := by unfold y; positivity
  have hl : (z:ℚ)^2 ≤ y := by
    have hh : z^2 ≤ ⌊y⌋₊ := by rw [sq];exact Nat.sqrt_le _
    exact (show (z:ℚ)^2 ≤ ↑⌊y⌋₊ by exact_mod_cast hh).trans (Nat.floor_le hy)
  have hu : y ≤ ((z:ℚ)+1)^2 := by
    have hh : ⌊y⌋₊ + 1 ≤ (z+1)^2 := Nat.lt_succ_sqrt' _
    exact (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hh)
  unfold y at hl hu
  have lo : (z:ℝ)^2 ≤ (m:ℝ)^2 * max (q:ℝ) 0 := by exact_mod_cast hl
  have up : (m:ℝ)^2 * max (q:ℝ) 0 ≤ ((z:ℝ)+1)^2 := by exact_mod_cast hu
  have he : (iso q m:ℝ) = (z:ℝ)/m := by
    change (((z:ℚ)/m:ℚ):ℝ) = _
    push_cast
    rfl
  dsimp only
  rw [he]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow]
    exact (div_le_iff₀ (by positivity)).2 (by linarith only [lo])
  · rw [← add_div,div_pow]
    exact (le_max_left (q:ℝ) 0).trans
      ((le_div_iff₀ (by positivity)).2 (by linarith only [up]))

theorem iso_good {q x : ℝ} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hl : r^2 ≤ max q 0) (hu : q ≤ (r+t)^2) (hq : |q-x| ≤ t^2) :
    |r-Real.sqrt x| ≤ 2*t := by
  obtain ⟨h1,h2⟩ := abs_le.mp hq
  have hn := Real.sqrt_nonneg x
  apply abs_le.mpr
  constructor
  · rw [le_sub_comm]
    exact (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith [mul_nonneg hr ht]⟩
  · rw [sub_le_iff_le_add]
    have hh : x ≤ (Real.sqrt x)^2 := (Real.sqrt_le_iff.mp (le_refl (Real.sqrt x))).2
    apply le_of_sq_le_sq _ (by positivity)
    exact hl.trans (max_le (by nlinarith [mul_nonneg ht hn]) (sq_nonneg _))

theorem Good.rad {f : Eval} {x : ℝ} (h : Good f x) : Good (rad f) (Real.sqrt x) := by
  intro p hp
  let m := 2*p
  have hm : 0 < m := by unfold m; omega
  have hq := h (m^2) (pow_pos hm 2)
  rw [Nat.cast_pow,← one_pow 2 (M:=ℝ),← div_pow] at hq
  obtain ⟨hr,hl,hu⟩ := iso_range (f (m^2)) m hm
  refine (iso_good hr (by positivity) hl hu hq).trans_eq ?_
  unfold m
  push_cast
  field_simp

end
end Impact.Numeric
end

/- 20  Impact.Price -/
section
/-!
Eliminate the common scale of the speeds. Each table has a price equal
to the best threshold it can certify under all positive rescalings.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Mix
theorem b_sq (w : Mix) : w.b ^ 2 ≤ w.a := by
  have hh : w.b ^ 2 ≤ (w.buy.d + w.sell.d) * w.a := by
    simp only [b,a,Side.p,Side.e]
    have he := mul_nonneg (mul_nonneg w.buy.dn w.sell.dn)
      (sq_nonneg (w.buy.z^2 - w.sell.z^2))
    linarith
  exact hh.trans (mul_le_of_le_one_left w.an w.space)

theorem x_abs (w : Mix) : |w.x| ≤ w.b := by
  unfold x b
  exact abs_sub_le_iff.2 ⟨by linarith [w.sell.pn],by linarith [w.buy.pn]⟩

theorem x_sq (w : Mix) : w.x^2 ≤ w.a := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) w.x_abs 2).trans w.b_sq

theorem z_sq (w : Mix) : w.z^2 ≤ w.b := by
  have h1 := mul_le_of_le_one_left w.buy.pn w.buy_le
  have h2 := mul_le_of_le_one_left w.sell.pn w.sell_le
  unfold z b
  nlinarith [w.buy.q_sq,w.sell.q_sq,mul_nonneg w.buy.qn w.sell.qn]

end Mix
namespace Tiles
variable {ι : Type} [Fintype ι] (p : Grid ι) (w : ι → Mix)

def price := max 0 (-p.J w / (2 * Real.sqrt (p.A w) * Real.sqrt (p.B w)))

theorem price_nn : 0 ≤ p.price w := le_max_left _ _

theorem J_zero (h : p.A w = 0 ∨ p.B w = 0) : p.J w = 0 := by
  have hx : ∀ i, (w i).x = 0 := by
    intro i
    rcases h with h|h
    · have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (p.cell j).pos.le (w j).an)).mp h i (Finset.mem_univ _)
      have ha := (mul_eq_zero.mp he).resolve_left (p.cell i).pos.ne'
      nlinarith [(w i).x_sq]
    · have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (p.cell j).pos.le (w j).bn)).mp h i (Finset.mem_univ _)
      have hb := (mul_eq_zero.mp he).resolve_left (p.cell i).pos.ne'
      exact abs_nonpos_iff.mp ((w i).x_abs.trans_eq hb)
  simp only [J,mat,hx,mul_zero,zero_mul,Finset.sum_const_zero]

theorem price_lower (hw : p.Balanced w) : p.price w ≤ threshold := by
  apply max_le threshold_nn
  rcases (p.A_nn w).eq_or_lt with he|ha
  · rw [← he,Real.sqrt_zero,mul_zero,zero_mul, div_zero]
    exact threshold_nn
  rcases (p.B_nn w).eq_or_lt with he|hb
  · rw [← he,Real.sqrt_zero,mul_zero, div_zero]
    exact threshold_nn
  let x := Real.sqrt (p.A w)
  let y := Real.sqrt (p.B w)
  have hx : 0 < x := Real.sqrt_pos.2 ha
  have hy : 0 < y := Real.sqrt_pos.2 hb
  have hx2 : x^2 = p.A w := Real.sq_sqrt ha.le
  have hy2 : y^2 = p.B w := Real.sq_sqrt hb.le
  have hk := div_pos hy hx
  have hh := threshold_safe.table p _ (p.balanced_mul w _ hk.le hw)
  rw [D_eq, J_mul,A_mul,B_mul,← hx2,← hy2] at hh
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hx) hy)).2
  change -p.J w ≤ threshold * (2 * x * y)
  have he : (y/x)^3 * p.J w + threshold * ((y/x)^4 * x^2 + (y/x)^2 * y^2) =
      (y/x)^3 * (p.J w + threshold * (2*x*y)) := by field_simp; ring
  rw [he] at hh
  linarith only [nonneg_of_mul_nonneg_right hh (pow_pos hk 3)]

theorem price_bound {s : ℝ} (h : p.price w ≤ s) (k : ℝ) (hk : 0 ≤ k) :
    0 ≤ k * p.J w + s * (k^2 * p.A w + p.B w) := by
  have hs := (p.price_nn w).trans h
  have hz : -p.J w ≤ s * (2 * Real.sqrt (p.A w) * Real.sqrt (p.B w)) := by
    rcases (p.A_nn w).eq_or_lt with he|ha
    · rw [p.J_zero w (Or.inl he.symm),← he, Real.sqrt_zero, neg_zero, mul_zero,zero_mul,mul_zero]
    rcases (p.B_nn w).eq_or_lt with he|hb
    · rw [p.J_zero w (Or.inr he.symm),← he, Real.sqrt_zero, neg_zero, mul_zero,mul_zero]
    exact (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans h)
  have ha : k * (2 * Real.sqrt (p.A w) * Real.sqrt (p.B w)) ≤ k^2 * p.A w + p.B w := by
    have he := sq_nonneg (k * Real.sqrt (p.A w) - Real.sqrt (p.B w))
    rw [sub_sq,mul_pow,Real.sq_sqrt (p.A_nn w),Real.sq_sqrt (p.B_nn w)] at he
    linarith only [he]
  linarith only [mul_le_mul_of_nonneg_left hz hk, mul_le_mul_of_nonneg_left ha hs]

theorem price_cost {s : ℝ} (h : p.price w ≤ s) :
    0 ≤ p.J w + s * p.D w := by
  rw [p.D_eq]
  simpa only [one_pow,one_mul] using p.price_bound w h 1 zero_le_one

end Tiles
end Impact
end
end

/- 21  Impact.Normalize -/
section
/-!
Normalize each sign to unit unweighted volume on a uniform mesh.
A lower bound on the normalized denominator turns an absolute error into
a relative one, even for strategies of arbitrarily small scale.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Tiles.variance (p : Grid ι) (w : ι → Mix) : p.B w ^ 2 ≤ p.A w := by
  have hh : ∑ i, (p.cell i).len * (2 * p.B w * (w i).b - p.B w ^ 2) ≤ p.A w :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by nlinarith [(w i).b_sq, sq_nonneg ((w i).b - p.B w)]) (p.cell i).pos.le
  have he : ∑ i, (p.cell i).len * (2 * p.B w * (w i).b - p.B w ^ 2) =
      2 * p.B w * p.B w - 1 * p.B w ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,p.sum_len,unit_len]
    simp_rw [mul_left_comm (Cell.len _) (2 * p.B w)]
    rw [← Finset.mul_sum]
    rfl
  rw [he] at hh
  linarith

def equal (n : ℕ) (hn : 0 < n) := Tiles.uniform unit n hn

theorem length_equal (hn : 0 < n) (i : Fin n) : ((equal n hn).cell i).len = 1/(n:ℝ) := by
  rw [equal,Tiles.uniform_len,unit_len]

theorem equal_mesh (hn : 0 < n) : (equal n hn).Mesh (1/(n:ℝ)) :=
  fun i => (length_equal hn i).le

def Normal (w : ι → Mix) : Prop :=
  (∑ i, (w i).buy.p) = 1 ∧ (∑ i, (w i).sell.p) = 1

theorem normal_B (hn : 0 < n) {w : Fin n → Mix} (hw : Normal w) :
    (equal n hn).B w = 2/(n:ℝ) := by
  simp only [Tiles.B,length_equal,← Finset.mul_sum,Mix.b,Finset.sum_add_distrib,hw.1,hw.2]
  ring

theorem normal_scale (hn : 0 < n) {w : Fin n → Mix} (hw : Normal w) (k : ℝ) :
    k * (4 * (1/(n:ℝ)^3)) ≤
      1/(n:ℝ) * (k^2 * (equal n hn).A w + (equal n hn).B w) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have ha := (equal n hn).variance w
  rw [normal_B hn hw] at ha ⊢
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left ha (sq_nonneg k)) _) (by positivity))
  field_simp
  nlinarith [sq_nonneg (2*k-1)]

theorem balance_equal (hn : 0 < n) (w : Fin n → Mix) :
    (equal n hn).Balanced w ↔ (∑ i, (w i).buy.p) = ∑ i, (w i).sell.p := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Tiles.Balanced,length_equal,← Finset.mul_sum,Mix.x,Finset.sum_sub_distrib]
  rw [mul_eq_zero,or_iff_right (by positivity), sub_eq_zero]

/-- It suffices to check all common rescalings of normalized profiles. -/
theorem normalized_upper (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    (H : ∀ w, Normal w → ∀ k : ℝ, 0 ≤ k →
      0 ≤ k * (equal n hn).J w + s * (k^2 * (equal n hn).A w + (equal n hn).B w)) :
    Safe (s + F (2*(1/(n:ℝ)))) := by
  apply Tiles.upper _ (equal_mesh hn) hs
  intro w hw
  let p := equal n hn
  let V := ∑ i, (w i).buy.p
  have he : V = ∑ i, (w i).sell.p := (balance_equal hn w).1 hw
  have hv : 0 ≤ V := Finset.sum_nonneg fun i _ => (w i).buy.pn
  rcases hv.eq_or_lt with hz|hp
  · have hb : p.B w = 0 := by
      simp only [p,Tiles.B,length_equal,← Finset.mul_sum,Mix.b,Finset.sum_add_distrib]
      rw [← he,show ∑ i, (w i).buy.p = 0 from hz.symm,← hz,add_zero,mul_zero]
    exact (by
      change 0 ≤ p.J w + s * p.D w
      rw [p.J_zero w (Or.inr hb),zero_add]
      exact mul_nonneg hs (p.D_nn w))
  let k := Real.sqrt V
  have hk : 0 < k := Real.sqrt_pos.2 hp
  have hk2 : k^2 = V := Real.sq_sqrt hv
  let u := fun i => (w i).mul k⁻¹ (inv_nonneg.mpr hk.le)
  have hp1 : ∀ i, (u i).buy.p = k⁻¹^2 * (w i).buy.p := by
    intro i
    simp only [u,Mix.mul,Side.p,Side.mul]
    ring
  have hp2 : ∀ i, (u i).sell.p = k⁻¹^2 * (w i).sell.p := by
    intro i
    simp only [u,Mix.mul,Side.p,Side.mul]
    ring
  have hh : Normal u := by
    have h : k⁻¹ ^ 2 * V = 1 := by rw [← hk2, inv_pow,inv_mul_cancel₀ (by positivity)]
    constructor
    · simp only [hp1,← Finset.mul_sum]
      exact h
    · simp only [hp2,← Finset.mul_sum, ← he,h]
  have ht := H u hh k hk.le
  unfold u at ht
  rw [Tiles.J_mul,Tiles.A_mul,Tiles.B_mul] at ht
  rw [Tiles.D_eq]
  have hf : k * (k⁻¹^3 * p.J w) + s * (k^2 * (k⁻¹^4 * p.A w) + k⁻¹^2 * p.B w) =
      (k⁻¹)^2 * (p.J w + s * (p.A w + p.B w)) := by field_simp
  rw [hf] at ht
  exact nonneg_of_mul_nonneg_right ht (by positivity)

end Impact
end
end

/- 22  Impact.Table -/
section
/-!
A finite maximum, with four integers between 0 and M per cell. Every
entry is an algebraic number given by arithmetic and square/fourth roots.
Cross-multiplication by the opposite total keeps volume balance exact.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Net
variable {n M : ℕ}

abbrev SideCode (n M : ℕ) := (Fin n → Fin (M+1)) × (Fin n → Fin (M+1))
abbrev Code (n M : ℕ) := SideCode n M × SideCode n M

def tick (M : ℕ) := 1 / ((M:ℝ) + 2)
theorem tick_pos (M : ℕ) : 0 < tick M := by unfold tick; positivity

def quota (a : SideCode n M) (i : Fin n) : ℝ := ((a.1 i).val:ℝ) * tick M
def time (a : SideCode n M) (i : Fin n) : ℝ := (((a.2 i).val:ℝ)+1) * tick M
def total (a : SideCode n M) := ∑ i, quota a i

theorem quota_nn (a : SideCode n M) (i : Fin n) : 0 ≤ quota a i :=
  mul_nonneg (by positivity) (tick_pos _).le
theorem total_nn (a : SideCode n M) : 0 ≤ total a :=
  Finset.sum_nonneg fun i _ => quota_nn _ i
theorem time_pos (a : SideCode n M) (i : Fin n) : 0 < time a i :=
  mul_pos (by positivity) (tick_pos _)

def side (a b : SideCode n M) (i : Fin n) : Side :=
  ⟨time a i,Real.sqrt (quota a i * total b / time a i), (time_pos _ _).le,Real.sqrt_nonneg _⟩

theorem side_p (a b : SideCode n M) (i : Fin n) :
    (side a b i).p = quota a i * total b := by
  unfold side Side.p
  dsimp only
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (quota_nn _ _) (total_nn _)) (time_pos _ _).le),
    mul_div_cancel₀ _ (time_pos _ _).ne']

def Valid (u : Code n M) := ∀ i, (u.1.2 i).val + (u.2.2 i).val ≤ M

instance (u : Code n M) : Decidable (Valid u) := by unfold Valid; infer_instance

def book (u : Code n M) (hu : Valid u) (i : Fin n) : Mix where
  buy := side u.1 u.2 i
  sell := side u.2 u.1 i
  space := by
    change time u.1 i + time u.2 i ≤ 1
    rw [time,time,← add_mul,tick,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    have hh : ((u.1.2 i).val:ℝ) + (u.2.2 i).val ≤ M := by exact_mod_cast hu i
    linarith

theorem book_balanced (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    (equal n hn).Balanced (book u hu) := by
  rw [balance_equal]
  simp only [book,side_p,← Finset.sum_mul,total]
  exact mul_comm _ _

def value (hn : 0 < n) (u : Code n M) :=
  if hu : Valid u then (equal n hn).price (book u hu) else 0

def table (n M : ℕ) (hn : 0 < n) :=
  Finset.univ.sup' Finset.univ_nonempty (fun u : Code n M => value hn u)

theorem price_le_table (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    (equal n hn).price (book u hu) ≤ table n M hn := by
  have hh := Finset.le_sup' (value hn) (Finset.mem_univ u)
  rw [value,dif_pos hu] at hh
  exact hh

theorem table_nn (n M : ℕ) (hn : 0 < n) : 0 ≤ table n M hn := by
  obtain ⟨u,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u : Code n M => value hn u)
  rw [table,h,value]
  split
  · exact Tiles.price_nn _ _
  · exact le_rfl

theorem table_le (n M : ℕ) (hn : 0 < n) : table n M hn ≤ threshold := by
  apply Finset.sup'_le
  intro u _
  unfold value
  split
  next hu => exact (equal n hn).price_lower _ (book_balanced hn u hu)
  next => exact threshold_nn

end Net
end Impact
end
end

/- 23  Impact.Scan -/
section
/-!
A streaming search. The recursion depth follows the number of coordinates.
The exponentially large finite type is never materialized. Correctness of
enumeration is expressed by the universal property of an upper bound.
-/
namespace Impact.Numeric

structure Scan (α : Type) where
  run : (α → ℚ) → ℚ → ℚ
  spec : ∀ f a r, run f a ≤ r ↔ a ≤ r ∧ ∀ x, f x ≤ r

namespace Scan
variable {α β : Type}

def prod (a : Scan α) (b : Scan β) : Scan (α × β) where
  run f t := a.run (fun x => b.run (fun y => f (x,y)) t) t
  spec f t r := by
    simp only [a.spec,b.spec,Prod.forall]
    exact ⟨fun h => ⟨h.1,fun x => (h.2 x).2⟩,fun h => ⟨h.1,fun x => ⟨h.1,h.2 x⟩⟩⟩

def image (a : Scan α) (e : α → β) (he : Function.Surjective e) : Scan β where
  run f := a.run (f ∘ e)
  spec f t r := by
    rw [a.spec]
    refine and_congr_right fun _ => ⟨?_,fun h x => h (e x)⟩
    intro h y
    obtain ⟨x,rfl⟩ := he y
    exact h x

def rangeLoop {n : ℕ} (f : Fin n → ℚ) (m : ℕ) (h : m ≤ n) (t : ℚ) : ℚ :=
  match m with
  | 0 => t
  | k+1 => rangeLoop f k (Nat.le_of_succ_le h) (max t (f ⟨k,h⟩))

theorem range_spec {n : ℕ} (f : Fin n → ℚ) (m : ℕ) (h : m ≤ n) (t r : ℚ) :
    rangeLoop f m h t ≤ r ↔ t ≤ r ∧ ∀ x, x.val < m → f x ≤ r := by
  induction m generalizing t with
  | zero => simp [rangeLoop]
  | succ m ih =>
    rw [rangeLoop,ih,max_le_iff]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,fun x hx => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with e|e
      · have he : x = ⟨m,h⟩ := Fin.ext e
        rwa [he]
      · exact c _ e
    · rintro ⟨a,b⟩
      exact ⟨⟨a,b ⟨m,h⟩ (Nat.lt_succ_self m)⟩,fun x hx => b x (Nat.lt_succ_of_lt hx)⟩

def fin (n : ℕ) : Scan (Fin n) where
  run f := rangeLoop f n le_rfl
  spec f t r := by
    rw [range_spec]
    exact and_congr_right fun _ => ⟨fun h x => h x x.isLt,fun h x _ => h x⟩

def funcs (a : Scan α) : (n : ℕ) → Scan (Fin n → α)
  | 0 => ⟨fun f t => max t (f Fin.elim0), by
      intro f t r
      rw [max_le_iff]
      exact and_congr_right fun _ => ⟨fun h x => by rwa [Subsingleton.elim x Fin.elim0],
        fun h => h _⟩⟩
  | n+1 => (a.prod (funcs a n)).image (fun u => Fin.cons u.1 u.2) (by
      intro v
      exact ⟨(v 0,Fin.tail v), Fin.cons_self_tail v⟩)

def codes (n M : ℕ) : Scan (Net.Code n M) :=
  let v := (fin (M+1)).funcs n
  let s := v.prod v
  s.prod s

theorem maximum [Fintype α] [Nonempty α] (a : Scan α) (f : α → ℚ) (hf : ∀ x, 0 ≤ f x) :
    a.run f 0 = Finset.univ.sup' Finset.univ_nonempty f := by
  let s := Finset.univ.sup' Finset.univ_nonempty f
  have hb : ∀ x, f x ≤ s := fun x => Finset.le_sup' f (Finset.mem_univ x)
  refine le_antisymm ((a.spec f 0 s).2 ?_) ?_
  · obtain ⟨x⟩ := ‹Nonempty α›
    exact ⟨(hf x).trans (hb x), hb⟩
  · exact Finset.sup'_le _ _ (fun x _ => ((a.spec f 0 _).1 le_rfl).2 x)

end Scan
end Impact.Numeric
end

/- 24  Impact.Compute -/
section
/-!
The executable arithmetic for each candidate is independent of the
real-valued formula in Table. The following equalities connect them.
-/
namespace Impact.Numeric
open Net
variable {n M : ℕ}

def qt (M : ℕ) : ℚ := 1 / ((M:ℚ) + 2)
def qtme (a : SideCode n M) (i : Fin n) := (((a.2 i).val:ℚ)+1) * qt M
def qc (a : SideCode n M) (i : Fin n) := ((a.1 i).val:ℚ) * qt M
def qp (a b : SideCode n M) (i : Fin n) := qc a i * ∑ j, qc b j
def qe (a b : SideCode n M) (i : Fin n) := qp a b i ^ 2 / qtme a i
def qq (a b : SideCode n M) (i : Fin n) := rad (const (qtme a i * qp a b i))

def qX (u : Code n M) (i : Fin n) := qp u.1 u.2 i - qp u.2 u.1 i
def qZ (u : Code n M) (i : Fin n) := sub (qq u.1 u.2 i) (qq u.2 u.1 i)
def qA (u : Code n M) : ℚ := ∑ i, 1/(n:ℚ) * (qe u.1 u.2 i + qe u.2 u.1 i)
def qB (u : Code n M) : ℚ := ∑ i, 1/(n:ℚ) * (qp u.1 u.2 i + qp u.2 u.1 i)

def qP (q : ℚ) := mul (const (16/21)) (rad (rad (const (max q 0 ^ 7))))
def ql (i : Fin n) := (i.val:ℚ) / n
def qr (i : Fin n) := ((i.val:ℚ)+1) / n
def qW (i j : Fin n) := add (sub (sub (qP (qr i - ql j)) (qP (qr i - qr j)))
    (qP (ql i - ql j))) (qP (ql i - qr j))
def qJ (u : Code n M) := sum (fun i => sum (fun j =>
  mul (mul (qW i j) (const (qX u i))) (qZ u j)))

/-- Rationalization uses sqrt(T)/T, with the total division convention at T=0. -/
def qValue (u : Code n M) : Eval :=
  if Valid u then
    let T := qA u * qB u
    peak (const 0) (mul (mul (qJ u) (const (-1/(2*T)))) (rad (const T)))
  else const 0

/-- A rational maximum with a streaming enumerator and an exact single-cell shortcut. -/
def algorithm (n M : ℕ) : Eval := fun p =>
  if n = 1 then 0 else (Scan.codes n M).run (fun u => qValue u p) 0

theorem qValue_nn (u : Code n M) (p : ℕ) : 0 ≤ qValue u p := by
  unfold qValue
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem one_cell (u : Code 1 M) (p : ℕ) : qValue u p = 0 := by
  have hx (i : Fin 1) : qX u i = 0 := by
    simp [qX,qp,Finset.univ_unique,Subsingleton.elim i (0:Fin 1),mul_comm]
  have hj : ∀ k, qJ u k = 0 := by simp [qJ,sum,mul,const,hx]
  unfold qValue
  split
  · simp [peak,mul,hj,const]
  · rfl

theorem algorithm_eq (n M : ℕ) :
    algorithm n M = largest (fun u : Code n M => qValue u) := by
  ext p
  rw [algorithm, largest]
  split
  next he =>
    subst n
    simp [one_cell]
  next => exact Scan.maximum _ _ (fun u => qValue_nn u p)

noncomputable section
theorem qt_eq (M : ℕ) : (qt M:ℝ) = tick M := by simp [qt,tick]

theorem time_eq (a : SideCode n M) (i : Fin n) : (qtme a i:ℝ) = (side a a i).d := by
  simp [qtme,qt_eq,side,time]

theorem qp_eq (a b : SideCode n M) (i : Fin n) : (qp a b i:ℝ) = (side a b i).p := by
  rw [side_p]
  simp [qp,qc,qt_eq,quota,total]

theorem qe_eq (a b : SideCode n M) (i : Fin n) : (qe a b i:ℝ) = (side a b i).e := by
  rw [qe,Rat.cast_div,Rat.cast_pow,qp_eq,time_eq,Side.p_sq,
    show (side a a i).d = (side a b i).d from rfl,mul_div_cancel_left₀ _ (show 0 < (side a b i).d from time_pos _ _).ne']

theorem qq_good (a b : SideCode n M) (i : Fin n) : Good (qq a b i) (side a b i).q := by
  have h := (good_const (qtme a i * qp a b i)).rad
  rw [Rat.cast_mul,time_eq,qp_eq,show (side a a i).d = (side a b i).d from rfl,
    ← Side.q_sq,Real.sqrt_sq (Side.qn _)] at h
  exact h

theorem qA_eq (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    (qA u:ℝ) = (equal n hn).A (book u hu) := by
  simp only [qA,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,
    Rat.cast_add,qe_eq,Tiles.A,length_equal,book,Mix.a]
theorem qB_eq (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    (qB u:ℝ) = (equal n hn).B (book u hu) := by
  simp only [qB,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,
    Rat.cast_add,qp_eq,Tiles.B,length_equal,book,Mix.b]

theorem qP_good (q : ℚ) : Good (qP q) (P q) := by
  have hh := (good_const (16/21)).mul (good_const (max q 0 ^ 7)).rad.rad
  push_cast at hh
  have h0 : 0 ≤ max (q:ℝ) 0 := le_max_right _ _
  have he : Real.sqrt (Real.sqrt (max (q:ℝ) 0 ^ 7)) = (max (q:ℝ) 0) ^ (7/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow, ← Real.rpow_mul (pow_nonneg h0 _),
        ← Real.rpow_natCast_mul h0]
    norm_num
  rw [he] at hh
  exact hh

theorem qW_good (hn : 0 < n) (i j : Fin n) :
    Good (qW i j) (W ((equal n hn).cell i) ((equal n hn).cell j)) := by
  have hl (k : Fin n) : (ql k:ℝ) = ((equal n hn).cell k).a := by
    simp [ql,equal,Tiles.uniform,Tiles.chain,unit,Cell.len,div_eq_mul_inv]
  have hr (k : Fin n) : (qr k:ℝ) = ((equal n hn).cell k).b := by
    simp [qr,equal,Tiles.uniform,Tiles.chain,unit,Cell.len,div_eq_mul_inv]
  have hh := (((qP_good (qr i - ql j)).sub (qP_good (qr i - qr j))).sub
    (qP_good (ql i - ql j))).add (qP_good (ql i - qr j))
  simp only [Rat.cast_sub,hl,hr] at hh
  exact hh

theorem qJ_good (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    Good (qJ u) ((equal n hn).J (book u hu)) := by
  apply Good.sum
  intro i
  apply Good.sum
  intro j
  have hh := good_const (qX u i)
  rw [qX,Rat.cast_sub,qp_eq,qp_eq] at hh
  exact ((qW_good hn i j).mul hh).mul ((qq_good _ _ _).sub (qq_good _ _ _))

theorem rationalize (x a b : ℝ) (ha : 0 ≤ a) :
    x * (-1/(2*(a*b))) * Real.sqrt (a*b) = -x/(2*Real.sqrt a*Real.sqrt b) := by
  rw [mul_assoc 2,← Real.sqrt_mul ha]
  by_cases h : Real.sqrt (a*b) = 0
  · simp [h]
  have hpos : 0 < a*b := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h))
  field_simp
  rw [Real.sq_sqrt hpos.le,mul_div_cancel_right₀ _ hpos.ne']

theorem qValue_good (hn : 0 < n) (u : Code n M) : Good (qValue u) (value hn u) := by
  by_cases hu : Valid u
  · have hh := (good_const 0).peak
      (((qJ_good hn u hu).mul (good_const (-1/(2*(qA u*qB u))))).mul
        (good_const (qA u*qB u)).rad)
    push_cast at hh
    rw [qA_eq hn u hu,qB_eq hn u hu,rationalize _ _ _ (Tiles.A_nn _ _)] at hh
    rw [qValue,if_pos hu,value,dif_pos hu]
    exact hh
  · rw [qValue,if_neg hu,value,dif_neg hu]
    simpa only [Rat.cast_zero] using good_const 0

theorem algorithm_good (n M : ℕ) (hn : 0 < n) :
    Good (algorithm n M) (table n M hn) := by
  rw [algorithm_eq]
  exact Good.largest (fun u => qValue_good hn u)

end
end Impact.Numeric
end

