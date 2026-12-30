import Impact.Whole.Adjoint
/-! A scalar certificate using the same coefficients in two passes.
All terminating decimals in this module denote exact rationals. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Relax
set_option maxHeartbeats 1000000

def test (r z q : ℝ) :=
  r + 1.05*(z^4-z^2) - z^2 + 6.35*(0.049*z^2 + z*q) + 6.5*(q^2/2 - z^2*q)

def floor4 (z : ℝ) := test 0.75 z (z^2-127/130*z)

theorem minorant (z q : ℝ) : floor4 z ≤ test 0.75 z q := by
  unfold floor4 test
  linarith only [sq_nonneg (q-(z^2-127/130*z))]

variable {x y z q r : ℝ}

private theorem left (hz : 0 ≤ z) (he : z ≤ 0.815) : 0 ≤ floor4 z := by
  let y := 0.815-z
  have hy : 0 ≤ y := sub_nonneg.mpr he
  have hh : 0 ≤ 0.75*(z+y)^4 + (1.05-6.5/2)*(0.815*z)^4 +
        6.35*(0.815*z)^3*(z+y) +
        (6.35*0.049-2.05-6.35^2/13)*(0.815*z)^2*(z+y)^2 := by
    ring_nf
    positivity
  rw [show z+y=0.815 by unfold y;ring] at hh
  unfold floor4 test
  linarith only [hh]

private theorem middle (hz : 0.815 ≤ z) (he : z ≤ 1.57) : 0 ≤ floor4 z := by
  let x := 1.57-z
  let y := z-0.815
  have hx : 0 ≤ x := sub_nonneg.mpr he
  have hy : 0 ≤ y := sub_nonneg.mpr hz
  have hh : 0 ≤ 0.75*(x+y)^4 + (1.05-6.5/2)*(0.815*x+1.57*y)^4 +
      6.35*(0.815*x+1.57*y)^3*(x+y) +
      (6.35*0.049-2.05-6.35^2/13)*(0.815*x+1.57*y)^2*(x+y)^2 := by
    ring_nf
    positivity
  rw [show x+y=0.755 by unfold x y;ring,show 0.815*x+1.57*y=0.755*z by unfold x y;ring] at hh
  unfold floor4 test
  linarith only [hh]

private theorem large (hz : 1.57 ≤ z) (he : q ≤ r) (hr : r ≤ 0.91) (c : ℝ) :
    test c z r ≤ test c z q := by
  have hl : 0 ≤ 6.5*z^2-6.35*z-6.5/2*(q+r) := by
    linarith only [he,hr,hz,sq_nonneg (z-1.57)]
  unfold test
  linarith only [mul_nonneg (sub_nonneg.mpr he) hl]

def Pass (r q : ℝ) := r = 0.85 ∧ q ≤ 0.91 ∨ r = 0.75 ∧ q ≤ 0.84

theorem test_nn (hz : 0 ≤ z) (hp : Pass r q) : 0 ≤ test r z q := by
  rcases le_total z 1.57 with h|h
  · have hf : 0 ≤ floor4 z := (le_total z 0.815).elim (left hz) (fun k => middle k h)
    have hg := hf.trans (minorant z q)
    rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩
    · unfold test at *;linarith only [hg]
    exact hg
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h
  rcases hp with ⟨rfl,hq⟩|⟨rfl,hq⟩
  · refine le_trans ?_ (large h hq le_rfl _)
    apply le_trans (b:=(x-0.12)^2*(8.5+2.7*x)) (by positivity)
    apply sub_nonneg.mp
    unfold test
    ring_nf
    positivity
  refine le_trans ?_ (large h hq (by norm_num) _)
  apply le_trans (b:=(x-0.06)^2*(8.6+2.3*x)) (by positivity)
  apply sub_nonneg.mp
  unfold test
  ring_nf
  positivity

theorem volume_point (m : Mix) (hp : Pass r |q|) :
    m.b ≤ r + 1.05*(m.a-m.b) + 6.35*(0.049*m.b + m.z*q) + 6.5*(q^2/2 - m.x*q) := by
  have h1 : Pass r q := by
    rcases hp with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inl ⟨h,(le_abs_self _).trans k⟩
    · exact Or.inr ⟨h,(le_abs_self _).trans k⟩
  have h2 : Pass r (-q) := by
    rcases hp with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inl ⟨h,(neg_le_abs _).trans k⟩
    · exact Or.inr ⟨h,(neg_le_abs _).trans k⟩
  have hr : 0 ≤ r := by rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have hs := mul_nonneg m.buy.dn (test_nn m.buy.zn h1)
  have ht := mul_nonneg m.sell.dn (test_nn m.sell.zn h2)
  have hu := mul_nonneg (sub_nonneg.mpr m.space) (show 0 ≤ r+6.5*(q^2/2) by positivity)
  unfold test at hs ht
  simp only [Mix.b,Mix.a,Mix.z,Mix.x,Side.e,Side.p,Side.q]
  linarith only [hs,ht,hu]

end Impact.Whole

