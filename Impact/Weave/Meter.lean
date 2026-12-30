import Impact.Weave.Gauge
/-! Charge a chord and a triangle to increments of one monotone sequence. -/
noncomputable section
namespace Impact.Weave
open Mesh Phase Relax
variable {m : ℝ → Mix} {h M D : ℝ} {n : ℕ} {b : ℝ → ℝ} {i j k : ℤ} {x z : ℤ → ℝ}

def jump (l i : ℤ) : ℝ := if i < l then 0 else 1

def meter (b : ℝ → ℝ) (n : ℕ) (h : ℝ) (i : ℤ) :=
  b (mark h i) + b (mark h (i+1)) + jump 0 i + jump n i

theorem jump_mono (l : ℤ) : Monotone (jump l) := by
  intro i j hij
  unfold jump
  split <;> split <;> first | norm_num1;done | omega

theorem jump_le (l i j : ℤ) : jump l j - jump l i ≤ 1 := by
  unfold jump
  split <;> split <;> norm_num

theorem Gauge.mono_mark (hb : Gauge m h M b) (hn : Step n h) (hij : i ≤ j) :
    b (mark h i) ≤ b (mark h j) := hb.mono (mark_ok _ _) (mark_ok _ _) (mark_mono hn.pos hij)

theorem Gauge.meter_mono (hb : Gauge m h M b) (hn : Step n h) :
    Monotone (meter b n h) := by
  intro i j hij
  exact add_le_add (add_le_add (add_le_add (hb.mono_mark hn hij)
    (hb.mono_mark hn (add_le_add_right hij 1))) (jump_mono _ hij)) (jump_mono _ hij)

theorem Gauge.meter_bound (hb : Gauge m h M b) (i j : ℤ) :
    meter b n h j - meter b n h i ≤ 4*M := by
  have he (i j : ℤ) : b (mark h j) - b (mark h i) ≤ M := by
    exact (sub_le_sub (hb.mono (mark_ok _ _) ⟨zero_le_one,le_rfl⟩ (mark_ok _ _).2)
      (hb.mono ⟨le_rfl,zero_le_one⟩ (mark_ok _ _) (mark_ok _ _).1)).trans hb.budget
  unfold meter
  linarith only [he i j,he (i+1) (j+1),jump_le 0 i j,jump_le n i j,hb.large]

theorem Gauge.meter_inner (hb : Gauge m h M b) (hn : Step n h) (hij : i < j) :
    b (mark h (j+1)) - b (mark h i) ≤ meter b n h j - meter b n h i := by
  unfold meter
  linarith only [hb.mono_mark hn (show i+1 ≤ j by omega),
    jump_mono 0 hij.le,jump_mono n hij.le]

theorem Gauge.meter_edge (hb : Gauge m h M b) (hn : Step n h) (hij : i ≤ j)
    (he : (i < 0 ∧ 0 ≤ j) ∨ (i < n ∧ (n:ℤ) ≤ j)) :
    1 ≤ meter b n h j - meter b n h i := by
  have he' : 1 ≤ jump 0 j - jump 0 i + (jump n j - jump n i) := by
    rcases he with he|he
    · rw [jump,if_neg (not_lt.mpr he.2),jump,if_pos he.1]
      linarith only [jump_mono n hij]
    · have he1 : jump n j - jump n i = 1 := by
        rw [jump,if_neg (not_lt.mpr he.2),jump,if_pos he.1,sub_zero]
      linarith only [he1,jump_mono 0 hij]
  unfold meter
  linarith only [he',hb.mono_mark hn hij,
    hb.mono_mark hn (show i+1 ≤ j+1 by omega)]

def distPower (x z : ℤ → ℝ) (i j : ℤ) :=
  |x j - x i|^2 + |z j - z i|^3

def Pay (x z : ℤ → ℝ) (i k j : ℤ) (U : ℝ) : Prop :=
  distPower x z i j + 104*((x j-x i)*(z i-z j)) ≤ U ∧
    |turn (x i) (z i) (x k) (z k) (x j) (z j)| ≤ U

theorem pay_box (ht : Track n h x z) (i k j : ℤ) : Pay x z i k j scale := by
  have he := ht.box j i
  have hf := ht.box i k
  have hg := ht.box j k
  constructor
  · have h1 : (x j-x i)*(z i-z j) ≤ 2400*2400 := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_sub_comm (z i)]
      exact mul_le_mul he.1 he.2 (abs_nonneg _) (by norm_num)
    unfold distPower scale
    linarith only [h1,pow_le_pow_left₀ (abs_nonneg _) he.1 2,pow_le_pow_left₀ (abs_nonneg _) he.2 3]
  · unfold turn scale
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul hf.1 hg.2 (abs_nonneg _) (by norm_num),
      mul_le_mul hf.2 hg.1 (abs_nonneg _) (by norm_num)]

structure Tension (n : ℕ) (h D : ℝ) (x z : ℤ → ℝ) : Prop where
  track : Track n h x z
  big : scale ≤ D
  control : ∃ r : ℤ → ℝ, Monotone r ∧ (∀ i j, r j - r i ≤ D) ∧
    ∀ i k j, i ≤ k → k ≤ j → Pay x z i k j (r j - r i)

theorem Gauge.tension (hb : Gauge m h M b) (hm : Best m) (hn : Step n h) :
    Tension n h (4*scale*M) (sample (X m) h 0) (sample (Z m) h 0) := by
  have ht := hm.profile.track hn (le_refl 0) hn.pos.le
  refine ⟨ht,by unfold scale; linarith only [hb.large],
    fun i => scale * meter b n h i,
    fun i j hij => mul_le_mul_of_nonneg_left (hb.meter_mono hn hij) scale_pos.le,
    fun i j => by linarith only [mul_le_mul_of_nonneg_left (hb.meter_bound (n:=n) i j) scale_pos.le],?_⟩
  intro i k j hik hkj
  rw [←mul_sub]
  have hij := hik.trans hkj
  have hd := sub_nonneg.mpr (hb.meter_mono hn hij)
  have hn' := mul_nonneg scale_pos.le hd
  by_cases he : (i < 0 ∧ 0 ≤ j) ∨ (i < n ∧ (n:ℤ) ≤ j)
  · have hu : scale ≤ scale*(meter b n h j-meter b n h i) :=
      le_mul_of_one_le_right scale_pos.le (hb.meter_edge hn hij he)
    exact ⟨(pay_box ht i k j).1.trans hu,(pay_box ht i k j).2.trans hu⟩
  by_cases h0 : j < 0 ∨ (n:ℤ) ≤ i
  · have hz (f : ℝ → ℝ) (l : ℤ) (hi : i ≤ l) (hj : l ≤ j) :
        sample f h 0 l = 0 := tight hn f l (by omega)
    simpa only [Pay,distPower,turn,hz _ i le_rfl hij,hz _ j hij le_rfl,hz _ k hik hkj,
      sub_self,abs_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
      mul_zero,add_zero,and_self] using hn'
  rcases hij.eq_or_lt with hij|hij
  · subst j
    rw [show k = i by omega]
    simp [Pay,distPower,turn]
  obtain ⟨y,q,H⟩ := hb.hulls hm hn (by omega) hij.le (by omega)
  have hi := H i le_rfl hij.le
  have hj := H j hij.le le_rfl
  have hk := H k hik hkj
  have hu := hb.meter_inner hn hij
  have hh := pressure_both hj hi (sub_nonneg.mpr (hb.mono_mark hn (by omega)))
  unfold Pay distPower scale
  constructor <;> linarith only [hu,hd,hh,hi.triangle hk hj]

end Impact.Weave
