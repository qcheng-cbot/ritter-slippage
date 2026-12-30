import Impact.Weave.Meter
/-! The budget on intervals telescopes. The odd correlation is approximately additive. -/
noncomputable section
namespace Impact.Weave
open Mesh Phase Finset
variable {h D : ℝ} {n : ℕ} {i j k l u : ℤ} {x z r : ℤ → ℝ}

theorem step_tel (f : ℤ → ℝ) (hl : l ≤ u) :
    ∑ i ∈ Icc l u, (f (i+1)-f i) = f (u+1)-f l := by
  induction u,hl using Int.le_induction with
  | base => simp
  | succ u hu ih =>
    rw [step_Icc (by omega),ih]
    ring

theorem pay_sum (hr : ∀ i j, r j-r i ≤ D) (hj : 0 ≤ j) (hl : l ≤ u) :
    ∑ i ∈ Icc l u, (r (i+j)-r i) ≤ (j:ℝ)*D := by
  induction j,hj using Int.le_induction with
  | base => simp
  | succ j hj ih =>
    have ha := step_tel (fun i => r (i+j)) hl
    dsimp only at ha
    have hh (i : ℤ) : r (i+(j+1)) - r i = (r (i+j)-r i)+(r (i+1+j)-r (i+j)) := by
      rw [show i+(j+1) = i+1+j by omega]
      ring
    simp_rw [hh]
    rw [sum_add_distrib,ha,Int.cast_add,Int.cast_one]
    linarith only [ih,hr (l+j) (u+1+j)]

def volumePower (n : ℕ) (x z : ℤ → ℝ) (j : ℤ) :=
  ∑ i ∈ Icc (-j) (n:ℤ), distPower x z i (i+j)

theorem volume_nn (n : ℕ) (x z : ℤ → ℝ) (j : ℤ) : 0 ≤ volumePower n x z j := by
  apply sum_nonneg
  intro i hi
  unfold distPower
  positivity

def evenPart (R : ℤ → ℝ) (j : ℤ) : ℝ := R j + R (-j) - 2*R 0
def oddPart (R : ℤ → ℝ) (j : ℤ) : ℝ := R j - R (-j)

theorem Tension.chords (ht : Tension n h D x z) (hj : 0 ≤ j) :
    h*volumePower n x z j + 104*evenPart (corr h x z) j ≤ (j:ℝ)*(h*D) := by
  obtain ⟨r,_,hr,hu⟩ := ht.control
  have hp : ∑ i ∈ Icc (-j) (n:ℤ), (distPower x z i (i+j)+104*sym x z j i) ≤ (j:ℝ)*D := by
    apply le_trans _ (pay_sum hr hj (by omega : -j ≤ (n:ℤ)))
    exact sum_le_sum fun i _ => (hu i i (i+j) le_rfl (by omega)).1
  have he : ∀ i ∉ Icc (-j) (n:ℤ), sym x z j i = 0 := by
    intro i hi
    rw [mem_Icc] at hi
    simp only [sym,ht.track.xp (i+j) (by omega),ht.track.xp i (by omega),sub_self,zero_mul]
  rw [evenPart,←sym_sum ht.track.zp.short,tsum_eq_sum he,volumePower]
  rw [sum_add_distrib,←mul_sum] at hp
  linarith only [mul_le_mul_of_nonneg_left hp ht.track.step.pos.le]

theorem Tension.evenPart (ht : Tension n h D x z) (hj : 0 ≤ j) :
    Weave.evenPart (corr h x z) j ≤ (j:ℝ)*(h*D) := by
  have hp := scale_pos.le.trans ht.big
  have hh := ht.track.step.pos
  have hj' : 0 ≤ (j:ℝ) := by exact_mod_cast hj
  linarith only [ht.chords hj,mul_nonneg hh.le (volume_nn n x z j),
    mul_nonneg hj' (mul_nonneg hh.le hp)]

def bend3 (x z : ℤ → ℝ) (j k i : ℤ) :=
  turn (x i) (z i) (x (i+j)) (z (i+j)) (x (i+(j+k))) (z (i+(j+k)))

theorem bend_sum (hz : Short z) (x : ℤ → ℝ) (j k : ℤ) (h : ℝ) :
    h * (∑' i, bend3 x z j k i) = oddPart (corr h x z) j +
      oddPart (corr h x z) k - oddPart (corr h x z) (j+k) := by
  have ha := hz.cross x j
  have hb := hz.cross x k
  have he (i) : bend3 x z j k i = cross x z j i + cross x z k (i+j) - cross x z (j+k) i := by
    simp only [bend3,turn,cross,add_assoc]
    ring
  simp_rw [he]
  rw [(ha.sum.add (hb.shift j).sum).tsum_sub (hz.cross x (j+k)).sum,
      ha.sum.tsum_add (hb.shift j).sum,trans_sum,mul_sub,mul_add,cross_sum hz,cross_sum hz,cross_sum hz]
  rfl

theorem Tension.oddPart (ht : Tension n h D x z) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    |Weave.oddPart (corr h x z) j + Weave.oddPart (corr h x z) k -
      Weave.oddPart (corr h x z) (j+k)| ≤ ((j+k:ℤ):ℝ)*(h*D) := by
  obtain ⟨r,_,hr,hu⟩ := ht.control
  have he : ∀ i ∉ Icc (-(j+k)) (n:ℤ), bend3 x z j k i = 0 := by
    intro i hi
    rw [mem_Icc] at hi
    simp only [bend3,turn,ht.track.xp (i+j) (by omega),ht.track.xp i (by omega),
      ht.track.xp (i+(j+k)) (by omega),sub_self,zero_mul,mul_zero]
  rw [←bend_sum ht.track.zp.short,tsum_eq_sum he,abs_mul,abs_of_pos ht.track.step.pos,
    mul_left_comm _ h]
  apply mul_le_mul_of_nonneg_left _ ht.track.step.pos.le
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (pay_sum hr (add_nonneg hj hk) (by omega : -(j+k) ≤ (n:ℤ)))
  exact sum_le_sum fun i _ => (hu i (i+j) (i+(j+k)) (by omega) (by omega)).2

end Impact.Weave
