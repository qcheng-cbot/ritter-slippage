import Impact.Relax.NoGap
/-! A larger space in which taking a probabilistic mixture is literally
linear. We allow an upper bound on expense. Replacing a mixed strategy
by its two nonzero levels can only reduce the upper bound. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

def Nice (x : ℝ → ℝ) := ∃ c, Relax.Field c x

namespace Nice

variable {x y : ℝ → ℝ}

theorem const (a : ℝ) : Nice (fun _ => a) :=
  ⟨|a|,measurable_const,fun _ => le_rfl⟩

theorem add (h : Nice x) (k : Nice y) : Nice (fun t => x t + y t) := by
  obtain ⟨_,hx⟩ := h; obtain ⟨_,hy⟩ := k
  exact ⟨_,hx.add hy⟩

theorem sub (h : Nice x) (k : Nice y) : Nice (fun t => x t - y t) := by
  obtain ⟨_,hx⟩ := h; obtain ⟨_,hy⟩ := k
  exact ⟨_,hx.sub hy⟩

theorem mul (h : Nice x) (k : Nice y) : Nice (fun t => x t * y t) := by
  obtain ⟨_,hx⟩ := h; obtain ⟨_,hy⟩ := k
  exact ⟨_,hx.times hy⟩

theorem power (h : Nice x) (n : ℕ) : Nice (fun t => x t^n) := by
  obtain ⟨_,hx⟩ := h
  exact ⟨_,hx.power n⟩

theorem ind (h : Nice x) {S : Set ℝ} (hs : MeasurableSet S) : Nice (S.indicator x) := by
  obtain ⟨c,hx⟩ := h
  refine ⟨c,hx.meas.indicator hs,fun t => ?_⟩
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht];exact hx.bound t
  · rw [indicator_of_notMem ht,abs_zero];exact hx.nn

theorem ig (h : Nice x) : Integrable x μ := h.choose_spec.ig

theorem meas (h : Nice x) : Measurable x := h.choose_spec.meas

theorem form_ig (h : Nice x) (k : Nice y) :
    Integrable (integrand x y) (rect unit unit) :=
  h.choose_spec.ig_form k.choose_spec _ _

theorem mass_add (h : Nice x) (k : Nice y) :
    unit.mass (fun t => x t + y t) = unit.mass x + unit.mass y :=
  integral_add h.ig k.ig

theorem masseq (h : Nice x) (k : Nice y) {a b : ℝ} :
    unit.mass (fun t => a * x t + b * y t) = a * unit.mass x + b * unit.mass y := by
  rw [((const a).mul h).mass_add ((const b).mul k),Cell.mass_mul,Cell.mass_mul]

end Nice

structure Book (M : ℝ) (m : ℝ → Mix) : Prop where
  nn : 0 ≤ M
  buy : Lane M (fun t => (m t).buy)
  sell : Lane M (fun t => (m t).sell)

structure Plan where
  x : ℝ → ℝ
  z : ℝ → ℝ
  c : ℝ → ℝ
  ok : ∃ M m, Book M m ∧ x = X m ∧ z = Z m ∧ ∀ t, (m t).cost ≤ c t
  nc : Nice c

namespace Plan

def ofBook {M : ℝ} {m : ℝ → Mix} (h : Book M m) : Plan :=
  ⟨X m, Z m, fun t => (m t).cost, ⟨_,_,h,rfl,rfl,fun _ => le_rfl⟩,
    ⟨_,(h.buy.e.add h.sell.e).add (h.buy.p.add h.sell.p)⟩⟩

def vol (a : Plan) := unit.mass a.x
def fuel (a : Plan) := unit.mass a.c

def harm (a b : Plan) := form unit unit a.x b.z

def value (a : Plan) := harm a a + threshold * a.fuel

theorem nx (a : Plan) : Nice a.x := by
  obtain ⟨_,_,h,hx,_⟩ := a.ok
  rw [hx];exact ⟨_,h.buy.p.sub h.sell.p⟩

theorem nz (a : Plan) : Nice a.z := by
  obtain ⟨_,_,h,_,hz,_⟩ := a.ok
  rw [hz];exact ⟨_,h.buy.q.sub h.sell.q⟩

theorem safe (a : Plan) (h : a.vol = 0) : 0 ≤ a.value := by
  obtain ⟨_,m,b,hx,hz,hc⟩ := a.ok
  have hs : Schedule _ m := ⟨b.buy,b.sell,by rw [← hx];exact h⟩
  have hh : harm a a = I m := by rw [harm,hx,hz];rfl
  have hf : A m + B m ≤ a.fuel := by
    unfold A B
    rw [← (show Nice (square m) from ⟨_,hs.a⟩).mass_add ⟨_,hs.b⟩]
    exact integral_mono (hs.a.add hs.b).ig a.nc.ig hc
  rw [value,hh]
  exact hs.safe.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf threshold_nn))

end Plan
end Impact.Choice
