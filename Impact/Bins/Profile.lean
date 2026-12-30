import Impact.Bins.Trace
import Impact.Whole.Stronger
/-! A target pair consists of two opposite speeds and the fractions of
time that would locally balance them. The norming of time and of the
speed bands is shared by every bin in the test. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

def tiltBand (A B e p : ℝ) : Prop :=
  16/17 < p-e ∧ 16*((1+e)*A) < (1-e)*B

structure Profile (ε A B e p : ℝ) : Prop where
  buy : 0 < A
  sell : 0 < B
  freq : 0 < p-e
  other : 0 < 1-p-e
  width : 0 < e
  small : e < 1
  rel : e < ε*p
  rev : e < ε*(1-p)
  tol : 2*e < ε
  eq : p*A = (1-p)*B
  split : tiltBand A B e p ∨ tiltBand B A e (1-p)

variable {ε A B e p k : ℝ}

theorem tilt_open (hp : 16/17 < p) (hb : 16*A < B) :
    ∀ᶠ z in 𝓝 (0:ℝ), tiltBand A B z p := by
  have ha : Continuous (fun z : ℝ => p-z) := by fun_prop
  have hx : Continuous (fun z : ℝ => 16*((1+z)*A)) := by fun_prop
  have hy : Continuous (fun z : ℝ => (1-z)*B) := by fun_prop
  exact (continuousAt_const.eventually_lt ha.continuousAt (by simpa using hp)).and
    (hx.continuousAt.eventually_lt hy.continuousAt (by simpa using hb))

theorem profile (hε : 0 < ε) (ha : 0 < A) (hb : 0 < B) (hp : 0 < p) (hd : 0 < 1-p)
    (h : 16*A < B ∨ 16*B < A) (he : p*A=(1-p)*B) : ∃ e, Profile ε A B e p := by
  have hg : ∀ᶠ z in 𝓝 (0:ℝ), tiltBand A B z p ∨ tiltBand B A z (1-p) := by
    rcases h with h|h
    · have hu : 16/17 < p := by
        apply lt_of_mul_lt_mul_right _ (add_nonneg ha.le hb.le)
        linarith only [h,he]
      exact (tilt_open hu h).mono fun _ hx => Or.inl hx
    have hu : 16/17 < 1-p := by
      apply lt_of_mul_lt_mul_right _ (add_nonneg ha.le hb.le)
      linarith only [h,he]
    exact (tilt_open hu h).mono fun _ hx => Or.inr hx
  obtain ⟨d,hz,hw⟩ := Phase.near hg
  let L := min (min p (1-p)) (min (min 1 d) (min (ε*p) (ε*(1-p))))
  have hl : 0 < L := by unfold L;positivity
  obtain ⟨e,he',hs⟩ := exists_between (lt_min hl (half_pos hε))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hs
  obtain ⟨⟨h3,h4⟩,⟨⟨h5,h6⟩,h7,h8⟩⟩ := by
    unfold L at h1
    simp only [lt_min_iff] at h1
    exact h1
  exact ⟨e,ha,hb,sub_pos.mpr h3,sub_pos.mpr h4,he',h5,h7,h8,by linarith only [h2],he,
    hw _ ⟨by linarith only [he',hz],by simpa using h6⟩⟩

theorem Profile.scale (h : Profile ε A B e p) (hk : 0 < k) :
    Profile ε (k*A) (k*B) e p := by
  refine ⟨mul_pos hk h.buy,mul_pos hk h.sell,h.freq,h.other,h.width,h.small,h.rel,h.rev,h.tol,?_,?_⟩
  · linarith only [congrArg (k*·) h.eq]
  rcases h.split with h|h
  · exact Or.inl ⟨h.1,by linarith only [mul_lt_mul_of_pos_left h.2 hk]⟩
  exact Or.inr ⟨h.1,by linarith only [mul_lt_mul_of_pos_left h.2 hk]⟩

end Impact.Bins

