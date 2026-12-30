import Impact.Basic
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
