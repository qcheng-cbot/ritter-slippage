import Impact.Phase.Holder
/-! Extension from active times. No sign branch has to be selected
measurably from the cubic at times when the sign is inactive. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Strict Choice
open Relax hiding cut reflect

structure Band (f : ℝ → ℝ) (m M K : ℝ) : Prop where
  low : 0 < m
  high : 0 < M
  pos : 0 < K
  span : ∀ t, m ≤ f t ∧ f t ≤ M
  reg : Regular f K

variable {v : ℝ → ℝ} {m M K : ℝ}

theorem envelope {S : Set ℝ} {q : ℝ → ℝ}
    (q_nn : ∀ x, 0 ≤ q x) (q_zero : q 0 = 0)
    (q_swap : ∀ a b, q (a-b) = q (b-a))
    (q_add : ∀ a b c, q (a-c) ≤ q (a-b) + q (b-c))
    (hM : m ≤ M) (hp : 0 < K)
    (hs : ∀ t ∈ S, m ≤ v t ∧ v t ≤ M)
    (hr : ∀ t ∈ S, ∀ u ∈ S, |v u - v t| ≤ K*q (u-t)) :
    ∃ f : ℝ → ℝ, (∀ t, m ≤ f t ∧ f t ≤ M) ∧
      (∀ t u, |f u - f t| ≤ K*q (u-t)) ∧ ∀ t ∈ S, f t = v t := by
  let A := fun t => insert m ((fun u => v u - K*q (u-t)) '' S)
  have ha (t : ℝ) : (A t).Nonempty := ⟨m,mem_insert _ _⟩
  have hb (t : ℝ) : ∀ z ∈ A t, z ≤ M := by
    rintro z (rfl | ⟨u,hu,rfl⟩)
    · exact hM
    exact (sub_le_self _ (mul_nonneg hp.le (q_nn _))).trans (hs u hu).2
  let f := fun t => sSup (A t)
  have hf (t z) (hz : z ∈ A t) : z ≤ f t := le_csSup ⟨M,hb t⟩ hz
  have hl (t) : m ≤ f t := hf t _ (mem_insert _ _)
  have hu (t u) : f u ≤ f t + K*q (u-t) := by
    apply csSup_le (ha u)
    rintro z (rfl | ⟨w,hw,rfl⟩)
    · exact (hl t).trans (le_add_of_nonneg_right (mul_nonneg hp.le (q_nn _)))
    have hi := hf t _ (mem_insert_of_mem _ (mem_image_of_mem (fun k => v k - K*q (k-t)) hw))
    dsimp only at hi
    linarith only [hi,mul_le_mul_of_nonneg_left (q_add w u t) hp.le]
  refine ⟨f,fun t => ⟨hl t,csSup_le (ha t) (hb t)⟩,?_,?_⟩
  · intro t u
    have he := hu u t
    rw [q_swap t u] at he
    rw [abs_le];constructor <;> linarith only [he,hu t u]
  intro t ht
  apply le_antisymm
  · apply csSup_le (ha t)
    rintro z (rfl | ⟨u,hu',rfl⟩)
    · exact (hs t ht).1
    linarith only [(abs_le.mp (hr t ht u hu')).2]
  simpa [q_zero] using hf t _ (mem_insert_of_mem _ (mem_image_of_mem (fun k => v k - K*q (k-t)) ht))

theorem extend {S : Set ℝ}
    (hm : 0 < m) (hM : m ≤ M) (hp : 0 < K)
    (hs : ∀ t ∈ S, m ≤ v t ∧ v t ≤ M)
    (hr : ∀ t ∈ S, ∀ u ∈ S, |v u - v t| ≤ K*rad (u-t)) :
    ∃ f, Band f m M K ∧ ∀ t ∈ S, f t = v t := by
  obtain ⟨f,hf,hg,he⟩ := envelope rad_nn rad_zero rad_swap rad_add hM hp hs hr
  exact ⟨f,⟨hm,hm.trans_le hM,hp,hf,hg⟩,he⟩

theorem Band.pos_at (h : Band v m M K) (t : ℝ) : 0 < v t := h.low.trans_le (h.span t).1

theorem Band.field (h : Band v m M K) : Relax.Field M v :=
  ⟨h.reg.cont.measurable,fun t => (abs_of_pos (h.pos_at t)).trans_le (h.span t).2⟩

theorem Band.square (h : Band v m M K) : Band (fun t => v t^2) (m^2) (M^2) (2*M*K) := by
  have hp := h.pos;have hm := h.low;have hu := h.high
  refine ⟨by positivity,by positivity,by positivity,fun t =>
    ⟨pow_le_pow_left₀ hm.le (h.span t).1 _,pow_le_pow_left₀ (h.pos_at t).le (h.span t).2 _⟩,?_⟩
  intro t u
  dsimp only
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos (h.pos_at u) (h.pos_at t)),mul_assoc (2*M)]
  exact mul_le_mul (by linarith only [(h.span u).2,(h.span t).2]) (h.reg t u)
    (abs_nonneg _) (by positivity)

end Impact.Phase

