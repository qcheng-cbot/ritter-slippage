import Impact.Choice.Ledger
/-! Convexity of the ledger at arbitrary finite bounds. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

structure Portion (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  sum : a+b = 1

namespace Portion
variable {M N a b : ℝ} {m n : ℝ → Mix}
variable (h : Portion a b)
include h

theorem hull (v w : Side) (hv : v.z ≤ M) (hw : w.z ≤ N) :
    Hull (max M N) (a*v.q+b*w.q) (a*v.p+b*w.p) (a*v.e+b*w.e) := by
  have hv' := side_hull (w:=v) (hv.trans (le_max_left M N))
  have hw' := side_hull (w:=w) (hw.trans (le_max_right M N))
  have nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :=
    add_nonneg (mul_nonneg h.left hx) (mul_nonneg h.right hy)
  refine ⟨nn v.qn w.qn,nn v.pn w.pn,nn v.en w.en,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hv'.limit h.left,mul_le_mul_of_nonneg_left hw'.limit h.right]
  · intro z
    have hl := mul_le_mul_of_nonneg_left (hv'.lower z) h.left
    have hr := mul_le_mul_of_nonneg_left (hw'.lower z) h.right
    unfold quartic at *
    linarith only [hl,hr]

theorem both (hm : Book M m) (hn : Book N n) (t : ℝ) :
    Both (max M N) 1
      (a*(m t).buy.q+b*(n t).buy.q) (a*(m t).buy.p+b*(n t).buy.p) (a*(m t).buy.e+b*(n t).buy.e)
      (a*(m t).sell.q+b*(n t).sell.q) (a*(m t).sell.p+b*(n t).sell.p) (a*(m t).sell.e+b*(n t).sell.e) := by
  refine ⟨zero_lt_one,h.hull _ _ (hm.buy.cap t) (hn.buy.cap t),
    h.hull _ _ (hm.sell.cap t) (hn.sell.cap t),?_⟩
  intro x y
  have hs (v : Mix) : spent x v.buy.q v.buy.p + spent y v.sell.q v.sell.p ≤ 1 :=
    (add_le_add (side_spent _ _) (side_spent _ _)).trans v.space
  have hl := mul_le_mul_of_nonneg_left (hs (m t)) h.left
  have hr := mul_le_mul_of_nonneg_left (hs (n t)) h.right
  unfold spent at hl hr ⊢
  linarith only [hl,hr,h.sum]

theorem book (hm : Book M m) (hn : Book N n) :
    Book (max M N) (fun t => (h.both hm hn t).mix) := by
  have hp := hm.nn.trans (le_max_left M N)
  refine ⟨hp,⟨?_,?_,fun t => (h.both hm hn t).buy.bounded zero_lt_one hp,
    fun t => (h.both hm hn t).mix.buy_le⟩,⟨?_,?_,fun t => (h.both hm hn t).sell.bounded zero_lt_one hp,
    fun t => (h.both hm hn t).mix.sell_le⟩⟩
  · exact ((measurable_const.mul hm.buy.p.meas).add (measurable_const.mul hn.buy.p.meas)).div
      ((measurable_const.mul hm.buy.q.meas).add (measurable_const.mul hn.buy.q.meas))
  · exact ((((measurable_const.mul hm.buy.q.meas).add (measurable_const.mul hn.buy.q.meas)).pow_const 2).div
      ((measurable_const.mul hm.buy.p.meas).add (measurable_const.mul hn.buy.p.meas))).div measurable_const
  · exact ((measurable_const.mul hm.sell.p.meas).add (measurable_const.mul hn.sell.p.meas)).div
      ((measurable_const.mul hm.sell.q.meas).add (measurable_const.mul hn.sell.q.meas))
  · exact ((((measurable_const.mul hm.sell.q.meas).add (measurable_const.mul hn.sell.q.meas)).pow_const 2).div
      ((measurable_const.mul hm.sell.p.meas).add (measurable_const.mul hn.sell.p.meas))).div measurable_const

def blend (v w : Plan) : Plan where
  x t := a*v.x t+b*w.x t
  z t := a*v.z t+b*w.z t
  c t := a*v.c t+b*w.c t
  nc := ((Nice.const a).mul v.nc).add ((Nice.const b).mul w.nc)
  ok := by
    obtain ⟨M,m,hv,hx,hz,hc⟩ := v.ok
    obtain ⟨N,n,hw,hu,hr,hd⟩ := w.ok
    refine ⟨_,_,h.book hv hw,?_,?_,?_⟩
    · ext t
      have he := (h.both hv hw t).match_all.1
      simp only [hx,hu,X,Mix.x,one_mul] at he ⊢
      linarith only [he]
    · ext t
      have he := (h.both hv hw t).match_all.2.1
      simp only [hz,hr,Z,Mix.z,one_mul] at he ⊢
      linarith only [he]
    · intro t
      obtain ⟨he,hf⟩ := (h.both hv hw t).match_all.2.2
      have ha := mul_le_mul_of_nonneg_left (hc t) h.left
      have hb := mul_le_mul_of_nonneg_left (hd t) h.right
      simp only [Mix.cost,Mix.a,Mix.b,one_mul] at ha hb he hf ⊢
      linarith only [ha,hb,he,hf]

end Portion
end Impact.Choice
