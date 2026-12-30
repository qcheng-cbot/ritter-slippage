import Impact.Fine.Part0
import Impact.Sheets.TilePlan
import Impact.Sheets.C0.Factors
import Impact.Cone.Linear
import Impact.Sheets.C0.Outside
import Impact.Sheets.C0.Ray0V0
import Impact.Bins.Blocks
import Impact.Illustration
import Impact.Gap.WitnessData

/-! Certificate fault injection. Each statement must reduce to false
    when a validated input is damaged. The original three-cell example
    and the first data point serve as positive controls. -/

set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Impact.Illustration

open Cert

example : verify sc rates 2192 100000 boxes = true := checked
-- Setting a higher target invalidates this witness.
example : verify sc rates 22 1000 boxes = false := by decide +kernel
-- Missing a row, an invalid denominator, or a slightly shifted volume.
example : verify sc rates 2192 100000 boxes.tail = false := by decide +kernel
example : verify sc rates 2192 0 boxes = false := by decide +kernel
example : verify sc (rates.set 0 ⟨0,1,2,1,4,86311260,0⟩) 2192 100000 boxes = false := by
  decide +kernel
-- The first fourth-root witness shifted by one unit.
example : verify sc rates 2192 100000 (boxes.set 0 [⟨595239,0,0,0⟩]) = false := by
  decide +kernel

end Impact.Illustration

namespace Impact.Gap.Panels

example : consistent 561 n0 = true := by decide +kernel
-- A missing segment, a wrong endpoint, a changed vector checksum.
example : fits nodes n0 [] = false := by decide +kernel
example : geom 561 { n0 with z := 1 } = false := by decide +kernel
example : consistent 561 {n0 with tot := n0.tot+1} = false := by decide +kernel
-- A shifted diagonal destroys the Gram residual bound.
example : near 561 { n0 with diag := n0.diag + 10^21 } n0 = false := by decide +kernel
-- A missing positive tangent parameter is rejected even on a valid pair.
example : corners {n1 with roots := 0} n2 n0 n1 = false := by decide +kernel
-- Index checks reject a truncated list starting at the second knot.
example : chain nodes.tail = false := by decide +kernel

end Impact.Gap.Panels


namespace Impact.Bins
-- With no charge for the clipped volume, a trade of size four clipped
-- to one is incorrectly counted in a band around one.
example : Reduced 4 1 ∧ toll (1/2)*mark (1^2) (1/2) 4 < read 1 1 (1/2) 1 := by
  have hx : ¬band (1^2) (1/2) 4 := by norm_num [band]
  unfold read
  rw [phi_zero 1 (by norm_num : -(1:ℝ) ≤ 0),phi_eq]
  norm_num [Reduced,toll,mark,hx,band]

-- The ratio at a boundary tie does not give the required strict margin.
example : ¬∃ e, 0 < e ∧ tiltBand (8/17) (128/17) e (16/17) := by
  rintro ⟨e,he,h⟩
  linarith only [he,h.1]
end Impact.Bins


namespace Impact.Sheets.C0
open Rank
-- The tree must cover every leaf. A missing disk or an enlarged
-- origin region is rejected.
example : Cone.whole [] chart = false := by decide +kernel
example : Cone.whole plateau .zero = false := by decide +kernel
example : Cone.check plateau (.box 133 false) 0 1 0 1 = false := by decide +kernel
example : Cone.check plateau .zero (-2400) 2400 0 2400 = true := by decide +kernel
example : Cone.check plateau .zero (-2401) 2400 0 2400 = false := by decide +kernel
-- The identity must carry every coefficient of a site. An altered
-- coefficient, extra site, or missing forward or reverse digit fails.
example : frame0.maps pt0 pt0 = true := by decide +kernel
example : frame0.maps pt0 {pt0 with r2 := pt0.r2+1} = false := by decide +kernel
example : frame0.agree [pt0] [pt0,pt1] = false := by decide +kernel
example : u0.digits.correct 561 = true := by decide +kernel
example : Cone.Row.correct {u0.digits with fwd := u0.digits.fwd+1} 561 = false := by decide +kernel
example : Cone.Row.correct {u0.digits with rev := 0} 561 = false := by decide +kernel
example : pairNear 561 u0 u0 = true := by decide +kernel
example : pairNear 561 {u0 with diag := u0.diag+10^20} u0 = false := by decide +kernel
-- Reversing a cone and skipping an intermediate sector both fail.
example : angle0.covers right endpt1 = true := by decide +kernel
example : angle0.covers endpt1 right = false := by decide +kernel
example : angle0.covers right endpt2 = false := by decide +kernel
-- One time slice in a radial comparison, followed by four corruptions.
private def coupon : Pay := ⟨3606,524289,524289,13792308220198916,13792308220198916⟩
example : t0_0.check pt0 coupon = true := by decide +kernel
example : t0_0.check pt0 {coupon with cash := 0} = false := by decide +kernel
example : t0_0.check pt0 {coupon with pp := 0} = false := by decide +kernel
example : t0_0.portion [pt0] [] = false := by decide +kernel
example : Rank.Ticket.check {t0_0 with h := 6000} pt0 coupon = false := by decide +kernel
-- A zero multiplier would give no contradiction.
example : Rank.Ticket.afford {t0_0 with mult := 0} [] [] = false := by decide +kernel
-- Time enclosures and the change of interpolation variable.
example : clear pt0 pt1 = true := by decide +kernel
example : clear {pt0 with level := 10^22} pt1 = false := by decide +kernel
example : bridge pt0 pt1 = true := by decide +kernel
example : bridge pt0 {pt1 with entry := []} = false := by decide +kernel
-- The uniform and remote lower bounds must both hold.
private def lower : Guard := ⟨40493081927,0,0,41055713998,0,0,0,0⟩
private def bill : Cap := ⟨3246,0,0,44602511249354385187577038649086344451063809,0,0,131075⟩
example : Guard.check anchor pt0 lower = true := by decide +kernel
example : Guard.check anchor pt0 {lower with big := 10^16} = false := by decide +kernel
example : Guard.check anchor pt0 {lower with g := 10^16} = false := by decide +kernel
example : slope0.check pt0 lower bill = true := by decide +kernel
example : slope0.check pt0 lower {bill with bill := 0} = false := by decide +kernel
example : slope0.check pt0 lower {bill with neg := 0} = false := by decide +kernel
end Impact.Sheets.C0

namespace Impact.Fine
example : Node.test sc cells node0p3 = true := by decide +kernel
example : Node.test sc cells {node0p3 with size := 2} = false := by decide +kernel
example : Node.test sc cells {node0p3 with bits := []} = false := by decide +kernel
example : Node.test sc cells {node0p3 with bits := [node0p3.bits.headD 0 + 1]} = false := by
  decide +kernel
example : Node.test sc cells {node0p3 with c := {node0p3.c with e := 0}} = false := by
  decide +kernel
example : chunk sc cells cells0 [node0p0,node0p1,node0p3,node0p2,node0p4] = false := by
  decide +kernel
example : total sc cells 2459460427 100000000000 = false := by decide +kernel
end Impact.Fine

