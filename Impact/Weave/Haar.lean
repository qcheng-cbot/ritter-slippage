import Impact.Weave.Density
/-! A dyadic refinement of the price is a sum of translated Haar responses. -/
noncomputable section
namespace Impact.Weave
open Strict Mesh Phase Relax Finset Set
variable {f : ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {h t : ℝ} {n : ℕ}

structure PulseLaw (K : ℝ → ℝ → ℝ → ℝ) : Prop where
  density : ∀ a b, Density (K a b) (3*rad (b-a))
  split : ∀ a b c t, K a c t = K a b t + K b c t

theorem pulse_ok : PulseLaw pulse :=
  ⟨pulse_dev,fun a b c t => by unfold pulse;ring⟩

theorem mirror_ok : PulseLaw mirrorPulse :=
  ⟨mirror_dev,fun a b c t => by unfold mirrorPulse;ring⟩

def bar (K : ℝ → ℝ → ℝ → ℝ) (h : ℝ) (i : ℤ) :=
  K (node h 0 i) (node h 0 (i+1))

def frame (K : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (n : ℕ) (h t : ℝ) :=
  ∑ i ∈ range n, sample f h 0 i * bar K h i t

theorem pulse_eq (hf : Field 1200 f) (hn : Step n h) :
    frame pulse f n h t =
    before (equal n hn.nat) (read (equal n hn.nat) f) t := by
  rw [before,average,total,←first_sample hn hf,frame,←Fin.sum_univ_eq_sum_range
    (fun i : ℕ => sample f h 0 i * bar pulse h i t)]
  apply sum_congr rfl
  intro i _
  rw [first_grid hn,row,mul_comm]
  rfl

theorem mirror_eq (hf : Field 1200 f) (hn : Step n h) :
    frame mirrorPulse f n h t =
    after (equal n hn.nat) (read (equal n hn.nat) f) t := by
  rw [after,average,total,←first_sample hn hf,frame,←Fin.sum_univ_eq_sum_range
    (fun i : ℕ => sample f h 0 i * bar mirrorPulse h i t)]
  apply sum_congr rfl
  intro i _
  rw [first_grid hn,col,mul_comm]
  rfl

theorem frame_close (hf : Field 1200 f) (hn : Step n h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |past f t - frame pulse f n h t| ≤ 14400*rad h ∧
    |future f t - frame mirrorPulse f n h t| ≤ 14400*rad h := by
  rw [pulse_eq hf hn,mirror_eq hf hn]
  exact prices_unit hf hn ht

theorem PulseLaw.bar_dev (hk : PulseLaw K) (h : ℝ) (i : ℤ) :
    Density (bar K h i) (3*rad h) := by
  have he := hk.density (node h 0 i) (node h 0 (i+1))
  rwa [show node h 0 (i+1)-node h 0 i=h by rw [node_add,add_sub_cancel_left]] at he

theorem PulseLaw.base (hk : PulseLaw K) (hf : Field 1200 f) :
    Density (frame K f 1 1) 3600 := by
  have hu := (hk.bar_dev 1 0).smul (sample f 1 0 0)
  have he : |sample f 1 0 0| * (3*rad 1) ≤ 3600 := by
    norm_num [rad]
    linarith only [sample_bound hf zero_lt_one 0 0]
  unfold frame
  simp only [range_one,sum_singleton,Nat.cast_zero]
  exact hu.weaken he

theorem PulseLaw.bar_split (hk : PulseLaw K) (h t : ℝ) (i : ℤ) :
    bar K h i t = bar K (h/2) (2*i) t + bar K (h/2) (2*i+1) t := by
  have hl : node (h/2) 0 (2*i) = node h 0 i := by unfold node;push_cast;ring
  have hr : node (h/2) 0 (2*i+1+1) = node h 0 (i+1) := by unfold node;push_cast;ring
  unfold bar
  rw [hl,hr]
  apply hk.split

theorem split_range (n : ℕ) (u : ℕ → ℝ) :
    ∑ i ∈ range (2*n), u i = ∑ i ∈ range n, (u (2*i)+u (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

def jumpAt (f : ℝ → ℝ) (h : ℝ) (i : ℕ) :=
  sample f h 0 (2*i:ℤ) - sample f h 0 (2*i+1:ℤ)

def layer (K : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (h : ℝ) (i : ℕ) (t : ℝ) :=
  (jumpAt f h i / 2) * (bar K h (2*i) t - bar K h (2*i+1) t)

theorem PulseLaw.haar (hk : PulseLaw K) (f : ℝ → ℝ) (n : ℕ) (h t : ℝ) :
    frame K f (2*n) (h/2) t - frame K f n h t = ∑ i ∈ range n, layer K f (h/2) i t := by
  have he : sample f h 0 = pair (sample f (h/2) 0) 0 := by
    rw [← sample_pair,mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))]
    simp
  rw [frame,frame,split_range,he,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [hk.bar_split h]
  simp only [pair,add_zero,layer,jumpAt,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

def load (f : ℝ → ℝ) (n : ℕ) (h : ℝ) :=
  ∑ i ∈ range n, |jumpAt f h i| * (3*rad h)

theorem PulseLaw.detail (hk : PulseLaw K) (f : ℝ → ℝ) (n : ℕ) (h : ℝ) :
    Density (fun t => frame K f (2*n) (h/2) t - frame K f n h t)
      (load f n (h/2)) := by
  simp_rw [hk.haar]
  apply Density.sum _ (layer K f (h/2)) _
  intro i _
  have he := ((hk.bar_dev (h/2) (2*i)).minus
    (hk.bar_dev (h/2) (2*i+1))).smul (jumpAt f (h/2) i/2)
  apply he.weaken
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

end Impact.Weave
