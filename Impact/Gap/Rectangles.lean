import Impact.Gap.Interpolation
/-! The four corner inequalities imply the estimate on a whole rectangle. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

variable {a b c e : Node} {t u h : ℝ} {r n : ℕ}

def quad (a b c e : Node) (t u : ℝ) := blend a b t
  (blend c e u (weight a c) (weight a e)) (blend c e u (weight b c) (weight b e))

theorem first_pass (had : Adj c e) (hc : Bounds n c) (he : Bounds n e)
    (hu : u ∈ Ioc c.tick e.tick) (hr : 0 < r)
    (hl : Test r h a c) (hm : Test r h a e) :
    blend c e u (weight a c) (weight a e) ≤
      a.base*rate r h a.tick u * blend c e u c.gain e.gain := by
  have he' := mul_le_mul_of_nonneg_left (gain_tangent had hc he hu hr h a.tick) (base_nn a)
  refine (blend_mono hu (show weight a c ≤ _ from hl) (show weight a e ≤ _ from hm)).trans ?_
  unfold blend at he' ⊢
  linarith only [he']

theorem rectangle (hab : Adj a b) (had : Adj c e) (hc : Bounds n c) (he : Bounds n e)
    (ht : t ∈ Ioc a.tick b.tick) (hu : u ∈ Ioc c.tick e.tick)
    (hr : 0 < r) (hh : 0 < h) (htu : u ≤ t)
    (h1 : Test r h a c) (h2 : Test r h a e) (h3 : Test r h b c) (h4 : Test r h b e) :
    quad a b c e t u ≤ pow34 t * blend c e u c.gain e.gain * (wt h (t-u)*d) := by
  have hy := blend_nn hu (gain_nn c) (gain_nn e)
  have hx := blend_nn ht (base_nn a) (base_nn b)
  have hp := mul_le_mul_of_nonneg_right (base_tangent hab ht hr h u) hy
  calc
    _ ≤ blend a b t (a.base*rate r h a.tick u * blend c e u c.gain e.gain)
        (b.base*rate r h b.tick u * blend c e u c.gain e.gain) :=
      blend_mono ht (first_pass had hc he hu hr h1 h2) (first_pass had hc he hu hr h3 h4)
    _ ≤ blend a b t a.base b.base * blend c e u c.gain e.gain * rate r h t u := by
      unfold blend at hp ⊢
      linarith only [hp]
    _ ≤ blend a b t a.base b.base * blend c e u c.gain e.gain * (wt h (t-u)*d) :=
      mul_le_mul_of_nonneg_left (tangent_rate hr hh htu) (mul_nonneg hx hy)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (base_cap hab ht) hy)
      (mul_nonneg (wt_nn hh _) (show 0 ≤ d by norm_num [d]))

theorem weight_zero (h : a.i ≤ c.i+1) : weight a c = 0 := by
  unfold weight link
  rw [if_neg (by omega),Nat.cast_zero,zero_div]

namespace Run
variable {L : List Node} (g : Run L) {i j k l : Fin L.length}
include g

theorem localized (hi : i.val+1 = j.val) (hk : k.val+1 = l.val)
    (ht : t ∈ Ioc (L.get i).tick (L.get j).tick) (hu : u ∈ Ioc (L.get k).tick (L.get l).tick) :
    (∑ m, ∑ p, rowC L m p * (density (L.get m) t * density (L.get p) u)) =
      quad (L.get i) (L.get j) (L.get k) (L.get l) t u * (rho profile.p t * rho profile.p u) := by
  have he (m : Fin L.length) :
      (∑ p, rowC L m p * (density (L.get m) t * density (L.get p) u)) =
      (rho profile.p u * blend (L.get k) (L.get l) u (rowC L m k) (rowC L m l)) * density (L.get m) t := by
    rw [←g.two hk hu (rowC L m),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  simp only [he]
  rw [g.two hi ht (fun m => rho profile.p u * blend (L.get k) (L.get l) u (rowC L m k) (rowC L m l))]
  unfold rowC quad weight blend
  ring

theorem below (hi : i.val+1 = j.val) (hk : k.val+1 = l.val) :
    ∀ᶠ m in atTop, ∀ t ∈ unit.dom, t ∈ Ioc (L.get i).tick (L.get j).tick →
      ∀ u ∈ unit.dom, u ∈ Ioc (L.get k).tick (L.get l).tick →
        quad (L.get i) (L.get j) (L.get k) (L.get l) t u * (rho profile.p t * rho profile.p u) ≤
          wt (step m) (t-u) * (d*q profile.p t*leftP profile.p u) := by
  have hh := g.edges hi hk
  simp only [corners,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  by_cases h : i.val ≤ k.val
  · refine Eventually.of_forall fun m t ht _ u hu _ => ?_
    have wh : ∀ x y : Fin L.length, x.val ≤ y.val+1 → weight (L.get x) (L.get y) = 0 :=
      fun x y he => weight_zero (by rw [index g.chain,index g.chain];exact he)
    simp only [quad,wh i k (by omega),wh i l (by omega),wh j k (by omega),wh j l (by omega),
      blend,mul_zero,add_zero,zero_mul]
    exact mul_nonneg (wt_nn (step_pos m) _)
      (mul_nonneg (mul_nonneg (show 0 ≤ d by norm_num [d])
      (mul_nonneg (amp_nn t) (pow_nonneg (profile.pos t (unit.sub ht)).le _))) (pow_nonneg (profile.pos u (unit.sub hu)).le _))
  · have order : k < i := lt_of_not_ge h
    have hno : ¬((L.get i).i ≤ (L.get k).i) := by rw [index g.chain,index g.chain];exact h
    obtain ⟨⟨⟨⟨hr,a⟩,b⟩,c⟩,e⟩ := hh.resolve_left hno
    filter_upwards [corner_sound hr a,corner_sound hr b,corner_sound hr c,corner_sound hr e]
      with m h1 h2 h3 h4
    intro t ht hti u hu huk
    have htime : (L.get l).tick ≤ (L.get i).tick := by
      rcases (show l ≤ i by omega).eq_or_lt with he|he
      · rw [he]
      · exact (g.sides he).2.trans (time_le (g.bounds i).lo)
    exact supported ht.1 hu.1 (step_pos m) (profile.pos t (unit.sub ht)) (profile.pos u (unit.sub hu))
      (rectangle (g.adj hi) (g.adj hk) (g.bounds k) (g.bounds l) hti huk hr
        (step_pos m) ((huk.2.trans htime).trans hti.1.le) h1 h2 h3 h4) (g.support hk huk)

theorem edge : Edge profile.p (fun i : Fin L.length => density (L.get i)) (rowC L) := by
  have hh (i j k l : Fin L.length) :
      ∀ᶠ m in atTop, i.val+1 = j.val → k.val+1 = l.val →
      ∀ t ∈ unit.dom, t ∈ Ioc (L.get i).tick (L.get j).tick →
      ∀ u ∈ unit.dom, u ∈ Ioc (L.get k).tick (L.get l).tick →
        quad (L.get i) (L.get j) (L.get k) (L.get l) t u * (rho profile.p t * rho profile.p u) ≤
          wt (step m) (t-u) * (d*q profile.p t*leftP profile.p u) := by
    by_cases hi : i.val+1=j.val
    · by_cases hk : k.val+1=l.val
      · exact (g.below hi hk).mono fun _ e _ _ => e
      · exact Eventually.of_forall fun _ _ he => (hk he).elim
    · exact Eventually.of_forall fun _ he => (hi he).elim
  have hs := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun k => eventually_all.mpr fun l => hh i j k l
  filter_upwards [hs] with m hm
  intro t ht u hu
  obtain ⟨i,j,hi,hi'⟩ := g.segment ht
  obtain ⟨k,l,hk,hk'⟩ := g.segment hu
  rw [g.localized hi hk hi' hk']
  exact hm i j k l hi hk t ht hi' u hu hk'

end Run
end Panels
end Impact.Gap
