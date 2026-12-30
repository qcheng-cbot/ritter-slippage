import Impact.Weave.Ladder
/-! A finite collection of Haar layers controls all price oscillations down to width h. -/
noncomputable section
namespace Impact.Weave
open Mesh Strict Phase Relax Set MeasureTheory
variable {m : ℝ → Mix} {n : ℕ} {h M N : ℝ} {f g : ℝ → ℝ}

def Counts (f b : ℝ → ℝ) (M : ℝ) : Prop :=
  b 1 - b 0 ≤ M ∧ ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ 1 → |f t-f s| ≤ b t-b s

theorem Density.counts (hf : Density f M) : ∃ b, Counts f b M := by
  obtain ⟨u,hi,hu,he⟩ := hf
  let b (t : ℝ) := ∫ x in Ioc (0:ℝ) t, |u x|
  have hd {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      b t-b s = ∫ x in Ioc s t, |u x| := by
    have ha : IntegrableOn (fun x => |u x|) (Ioc 0 s) :=
      IntegrableOn.mono_set hi.abs (Ioc_subset_Ioc le_rfl (hst.trans ht))
    have hb : IntegrableOn (fun x => |u x|) (Ioc s t) :=
      IntegrableOn.mono_set hi.abs (Ioc_subset_Ioc hs ht)
    unfold b
    rw [←intervalIntegral.integral_of_le (hs.trans hst),←intervalIntegral.integral_of_le hs,
      ←intervalIntegral.integral_of_le hst,sub_eq_iff_eq_add',←intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs |>.2 ha)
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hst |>.2 hb)]
  refine ⟨b,by rw [hd le_rfl zero_le_one le_rfl];exact hu,?_⟩
  intro s t hs hst ht
  rw [hd hs hst ht,he hs hst ht]
  exact abs_integral_le_integral_abs

theorem Counts.mono (hf : Counts f g M) : MonotoneOn g (Icc 0 1) :=
  fun _ hs _ ht hst => sub_nonneg.mp ((abs_nonneg _).trans (hf.2 hs.1 hst ht.2))

theorem from_density (hf : Density f M) (hg : Density g M) (hN : 1 ≤ N)
    (hb : 2*M+28800 ≤ N)
    (he : ∀ t ∈ Icc (0:ℝ) 1,
      |past (Z m) t-f t| ≤ 14400*h ∧ |future (X m) t-g t| ≤ 14400*h) :
    Controls m h N := by
  obtain ⟨b,hf⟩ := hf.counts
  obtain ⟨c,hg⟩ := hg.counts
  refine ⟨fun t => b t+c t+28800*t,hN,?_,?_,?_⟩
  · intro s hs t ht hst
    exact add_le_add (add_le_add (hf.mono hs ht hst) (hg.mono hs ht hst))
      (mul_le_mul_of_nonneg_left hst (by norm_num))
  · dsimp only
    linarith only [hf.1,hg.1,hb]
  · intro s u t hs hsu hut ht hw
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs,(hsu.trans hut).trans ht⟩
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hs.trans hsu,hut.trans ht⟩
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨(hs.trans hsu).trans hut,ht⟩
    have h1 := abs_le.mp (he u hu').1
    have h2 := abs_le.mp (he s hs').1
    have h3 := abs_le.mp (he u hu').2
    have h4 := abs_le.mp (he s hs').2
    have hf' := abs_le.mp (hf.2 hs hsu hu'.2)
    have hg' := abs_le.mp (hg.2 hs hsu hu'.2)
    constructor
    · rw [abs_le]
      constructor <;> linarith only [hw,h1.1,h1.2,h2.1,h2.2,hf'.1,hf'.2,
        hf.mono hu' ht' hut,hg.mono hs' ht' (hsu.trans hut)]
    · rw [abs_le]
      constructor <;> linarith only [hw,h3.1,h3.2,h4.1,h4.2,hg'.1,hg'.2,
        hg.mono hu' ht' hut,hf.mono hs' ht' (hsu.trans hut)]

def budgetLog (n : ℕ) := (2:ℝ)*10^10*(8+Nat.log 2 n)

theorem log_rates (hm : Best m) : Rates m budgetLog := by
  constructor
  · intro n h hn
    have hi := Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)
    have hu := both_coarse hm (cutoff n)
    refine from_density hu.1 hu.2 ?_ ?_ ?_
    · unfold budgetLog
      linarith only [hi]
    · unfold budgetLog cost cutoff
      push_cast
      linarith only [hi]
    · intro t ht
      have hh := mul_le_mul_of_nonneg_left (cutoff_est hn) (by norm_num : (0:ℝ) ≤ 14400)
      exact ⟨(frame_close hm.profile.right (dy_step (cutoff n)) ht).1.trans hh,
        (frame_close hm.profile.left (dy_step (cutoff n)) ht).2.trans hh⟩
  · intro n hn
    rw [budgetLog,budgetLog,mul_comm (2:ℕ) n,Nat.log_mul_base (by decide) (by omega)]
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)]

end Impact.Weave
