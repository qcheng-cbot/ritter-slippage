import Impact.Gap.Nodes
/-! Linear interpolation and the two contributions to the mass at a knot. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

def rising (a b : ℝ) := (Ioc a b).indicator (fun t => rho profile.p t * ((t-a)/(b-a)))
def falling (a b : ℝ) := (Ioc a b).indicator (fun t => rho profile.p t * ((b-t)/(b-a)))
def density (u : Node) (t : ℝ) := rising u.left u.tick t + falling u.tick u.right t

def wl (u v : Node) (t : ℝ) := (v.tick-t)/(v.tick-u.tick)
def wr (u v : Node) (t : ℝ) := (t-u.tick)/(v.tick-u.tick)
def blend (u v : Node) (t a b : ℝ) := wl u v t * a + wr u v t * b

theorem ig_rising (a b : ℝ) : IntegrableOn (rising a b) unit.dom :=
  (Strict.mul_on unit (rho_int profile.cp)
    (show Continuous (fun t => (t-a)/(b-a)) by fun_prop)).indicator measurableSet_Ioc

theorem ig_falling (a b : ℝ) : IntegrableOn (falling a b) unit.dom :=
  (Strict.mul_on unit (rho_int profile.cp)
    (show Continuous (fun t => (b-t)/(b-a)) by fun_prop)).indicator measurableSet_Ioc

theorem density_nn (u : Node) {t : ℝ} (ht : t ∈ unit.dom) : 0 ≤ density u t := by
  have hh := rho_nn profile.pos ht
  unfold density rising falling
  apply add_nonneg
  · by_cases h : t ∈ Ioc u.left u.tick
    · rw [indicator_of_mem h]
      exact mul_nonneg hh (div_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr (h.1.le.trans h.2)))
    · rw [indicator_of_notMem h]
  · by_cases h : t ∈ Ioc u.tick u.right
    · rw [indicator_of_mem h]
      exact mul_nonneg hh (div_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (h.1.le.trans h.2)))
    · rw [indicator_of_notMem h]

theorem outside {u : Node} {t : ℝ} (h : t ≤ u.left ∧ t ≤ u.tick ∨ u.tick < t ∧ u.right < t) :
    density u t = 0 := by
  have hl : t ∉ Ioc u.left u.tick := by simp only [mem_Ioc];rintro ⟨a,b⟩;rcases h with h|h <;> linarith
  have hr : t ∉ Ioc u.tick u.right := by simp only [mem_Ioc];rintro ⟨a,b⟩;rcases h with h|h <;> linarith
  rw [density,rising,falling,indicator_of_notMem hl,indicator_of_notMem hr,zero_add]

variable {u v : Node} {t : ℝ}

theorem Adj.tick_lt (h : Adj u v) : u.tick < v.tick := time_lt h.lt

theorem weights (ht : t ∈ Ioc u.tick v.tick) : 0 ≤ wl u v t ∧ 0 ≤ wr u v t :=
  ⟨div_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (ht.1.le.trans ht.2)),
   div_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr (ht.1.le.trans ht.2))⟩

theorem Adj.blend_num (_h : Adj u v) (t x y : ℝ) :
    blend u v t x y = ((v.tick-t)*x + (t-u.tick)*y)/(v.tick-u.tick) := by
  unfold blend wl wr;ring

theorem unity (h : Adj u v) (t : ℝ) : wl u v t + wr u v t = 1 := by
  rw [wl,wr,← add_div,sub_add_sub_cancel,div_self (sub_pos.mpr h.tick_lt).ne']

theorem blend_time (h : Adj u v) (t : ℝ) : blend u v t u.tick v.tick = t := by
  rw [h.blend_num,div_eq_iff (sub_pos.mpr h.tick_lt).ne'];ring

theorem blend_ramp (h : Adj u v) (t : ℝ) (a b : Z) :
    Ramp.atT ⟨u.z^4,v.z^4,a,b⟩ t = blend u v t (a.val/J) (b.val/J) := by
  have he : (u.z:ℝ)^4 = S*u.tick := by simpa [Node.tick] using (time_scaled u.z).symm
  have hf : (v.z:ℝ)^4 = S*v.tick := by simpa [Node.tick] using (time_scaled v.z).symm
  have hp := sub_pos.mpr h.tick_lt
  have hj := Jpos
  have hs := Spos
  rw [h.blend_num]
  simp only [Ramp.atT,Ramp.num,Ramp.width,Nat.cast_sub (Nat.pow_le_pow_left h.lt.le 4),
    Nat.cast_pow,he,hf,←mul_sub]
  field_simp

theorem value_left (h : Adj u v) (ht : t ∈ Ioc u.tick v.tick) :
    density u t = rho profile.p t * wl u v t := by
  have e : u.right = v.tick := congrArg time h.r
  have he : t ∉ Ioc u.left u.tick := fun hh => ht.1.not_ge hh.2
  rw [density,rising,falling,e,indicator_of_notMem he,indicator_of_mem ht,zero_add];rfl

theorem value_right (h : Adj u v) (ht : t ∈ Ioc u.tick v.tick) :
    density v t = rho profile.p t * wr u v t := by
  have e : v.left = u.tick := congrArg time h.l.symm
  have he : t ∉ Ioc v.tick v.right := fun hh => hh.1.not_ge ht.2
  rw [density,rising,falling,e,indicator_of_notMem he,indicator_of_mem ht,add_zero];rfl

namespace Run
variable {L : List Node} (h : Run L) {i j : Fin L.length}
include h

theorem two (hij : i.val+1 = j.val) (ht : t ∈ Ioc (L.get i).tick (L.get j).tick)
    (f : Fin L.length → ℝ) :
    ∑ k, f k * density (L.get k) t =
      rho profile.p t * blend (L.get i) (L.get j) t (f i) (f j) := by
  rw [←Finset.sum_subset (Finset.subset_univ {i,j}) (by
    intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    have hh : density (L.get k) t = 0 := by
      apply outside
      have hb := h.bounds k
      rcases (show k < i ∨ j < k by omega) with h0|h0
      · have he := (h.sides h0).1.trans_lt ht.1
        exact Or.inr ⟨(time_le hb.hi).trans_lt he,he⟩
      · have he := ht.2.trans (h.sides h0).2
        exact Or.inl ⟨he,he.trans (time_le hb.lo)⟩
    rw [hh,mul_zero]),Finset.sum_pair (show i ≠ j by omega),
    value_left (h.adj hij) ht,value_right (h.adj hij) ht]
  unfold blend;ring

theorem split : Split profile.p (fun i : Fin L.length => density (L.get i)) := by
  refine ⟨fun i => (ig_rising _ _).add (ig_falling _ _),fun i _ ht => density_nn _ ht,?_⟩
  intro t ht
  obtain ⟨i,j,hij,he⟩ := h.segment ht
  simpa only [blend,one_mul,mul_one,unity (h.adj hij) t] using h.two hij he (fun _ => 1)

end Run
end Panels
end Impact.Gap
