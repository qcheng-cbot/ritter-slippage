import Impact.Moving.Balance
/-! A local rigidity criterion for pairs of functions satisfying a
two-point inequality and same-sign Hölder regularity. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

open Strict

structure Tracks (b v : ℝ → ℝ) (m M K t : ℝ) : Prop where
  small : m ≤ |v t|
  big : |v t| ≤ M
  sign : b t = 1 ↔ 0 < v t
  same : Same b v K t

variable {b v x z : ℝ → ℝ} {m M K t w c r R d : ℝ}

theorem Tracks.secant (ht : Tracks b v m M K t) (hw : Tracks b v m M K w)
    (hb : Flag b) (hne : b w ≠ b t) :
    ∃ A : ℝ, m ≤ A ∧ |A| ≤ 2*M ∧ v w-v t = A*(b w-b t) := by
  refine ⟨|v w|+|v t|,hw.small.trans (le_add_of_nonneg_right (abs_nonneg _)),?_,?_⟩
  · rw [abs_of_nonneg (by positivity),two_mul];exact add_le_add hw.big ht.big
  rcases hb.bit t with h|h
  · have h' : b w = 1 := (hb.bit w).resolve_left (fun hu => hne (hu.trans h.symm))
    have hy := le_of_not_gt (mt ht.sign.mpr (by rw [h];norm_num))
    rw [abs_of_pos (hw.sign.mp h'),abs_of_nonpos hy,h,h'];ring
  have h' : b w = 0 := (hb.bit w).resolve_right (fun hu => hne (hu.trans h.symm))
  have hy := le_of_not_gt (mt hw.sign.mpr (by rw [h'];norm_num))
  rw [abs_of_pos (ht.sign.mp h),abs_of_nonpos hy,h,h'];ring

def Swaps (x z : ℝ → ℝ) (t w : ℝ) :=
  (x w-x t)*Δ (past z) t w + (z w-z t)*Δ (future x) t w ≤ 0

structure Law (b x z : ℝ → ℝ) (P : ℝ → Prop) (c R m M K d : ℝ) : Prop where
  bits : Flag b
  nx : Nice x
  nz : Nice z
  radius : 0 < R
  margin : 0 < d
  bottom : 0 < m
  top : 0 < M
  coef : 0 ≤ K
  inside : ∀ t ∈ win c R, d ≤ t ∧ d ≤ 1-t
  ae : ∀ᵐ t : ℝ, t ∈ win c R → P t
  bound : ∀ t, P t → Tracks b x m M K t ∧ Tracks b z m M K t
  swap : ∀ t w, P t → P w → Swaps x z t w

variable {P : ℝ → Prop}

theorem Law.tests (H : Law b x z P c R m M K d) : Tests b c R := by
  intro r hr hu
  have hl := lip_pos hr
  have hM := H.top
  have hK := H.coef
  have hm := H.bottom
  have hg := G_nn d
  refine ⟨2*allowance d (charge M K r)/m,by unfold allowance charge;positivity,?_⟩
  intro h hh h1
  have hw := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae H.ae
  apply ae_restrict_of_ae
  filter_upwards [H.ae,hw] with t ht hw'
  intro he
  have hi : t ∈ win c (r/2) := by_contra fun hn => he (cut_off hr hn)
  have hi' : t ∈ win c R := win_mono (by linarith) hi
  have hj : t+h ∈ win c R := ⟨by linarith [hi.1],by linarith [hi.2]⟩
  have hp := ht hi'
  have hq := hw' hj
  by_cases hne : b (t+h) = b t
  · simp only [diff,hne,sub_self,zero_mul,abs_zero,mul_zero,le_refl]
  obtain ⟨hx,hz⟩ := H.bound t hp
  obtain ⟨hx',hz'⟩ := H.bound (t+h) hq
  obtain ⟨A,ha,ha',hA⟩ := hx.secant hx' H.bits hne
  obtain ⟨B,hb,hb',hB⟩ := hz.secant hz' H.bits hne
  have hf := H.bits.matched H.nx H.nz (H.inside _ hi').1 (H.inside _ hj).2
    (le_add_of_nonneg_right hh.le) H.margin hr hM hm hK hx.big hz.big ha ha' hb hb' hne
    hA hB hx.same hx'.same hz.same hz'.same (H.swap _ _ hp hq) c
  rw [add_sub_cancel_left] at hf
  exact hf

theorem Law.flat (H : Law b x z P c R m M K d) :
    ∃ r a : ℝ, 0 < r ∧ r ≤ R ∧ (a = 0 ∨ a = 1) ∧
      ∀ᵐ t : ℝ, t ∈ win c r → b t = a := by
  apply H.bits.flat H.radius _ H.tests
  intro t ht
  obtain ⟨ha,hb⟩ := H.inside t ht
  exact ⟨H.margin.trans_le ha,by change t ≤ 1;linarith [H.margin]⟩

end Impact.Moving
