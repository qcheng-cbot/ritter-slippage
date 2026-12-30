import Impact.Gap.Data
/-! The ordered knots and the two endpoints of the segment containing a time. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

def Node.tick (u : Node) := time u.z
def Node.mean (u : Node) := (u.y:ℝ)/S
def Node.left (u : Node) := time u.l
def Node.right (u : Node) := time u.r
def Node.gain (u : Node) := (u.a:ℝ)/J
def Node.base (u : Node) := ((u.z:ℝ)/T)^3

theorem time_le {a b : ℕ} (h : a ≤ b) : time a ≤ time b := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact (time_lt h).le

theorem time_nn (a : ℕ) : 0 ≤ time a := time_ends.1 ▸ time_le (Nat.zero_le a)
theorem time_max {a : ℕ} (h : a ≤ T) : time a ≤ 1 := time_ends.2 ▸ time_le h

structure Bounds (n : ℕ) (u : Node) : Prop where
  lo : u.l ≤ u.z
  hi : u.z ≤ u.r
  top : u.r ≤ T
  down : u.y ≤ u.z^4
  start : u.i = 0 → u.z = 0
  last : u.i+1 = n → u.z = T

structure Adj (u v : Node) : Prop where
  r : u.r = v.z
  l : u.z = v.l
  lt : u.z < v.z
  bias : v.a*v.y ≤ v.a*u.z^4 + (v.z^4-u.z^4)*u.a

structure Run (L : List Node) : Prop where
  chain : Panels.chain L = true
  ready : ∀ u ∈ L, Ready L u

namespace Run
variable {L : List Node} (h : Run L)
include h

theorem arith (i : Fin L.length) : arithmetic L (L.get i) = true := (h.ready _ (L.get_mem i)).1

theorem cons (i : Fin L.length) : consistent L.length (L.get i) = true := by
  have hc := h.arith i
  simp only [arithmetic,Bool.and_eq_true] at hc
  exact hc.1.1

theorem bounds (i : Fin L.length) : Bounds L.length (L.get i) := by
  have hc := h.cons i
  simp only [consistent,Bool.and_eq_true] at hc
  have he := hc.2.1.1
  simp only [geom,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := he
  exact ⟨a,b,c,d,fun h0 => e.resolve_left (not_not.mpr h0),fun h0 => f.resolve_left (not_not.mpr h0)⟩

theorem order {i j : Fin L.length} (hij : i < j) : ordered (L.get i) (L.get j) = true := by
  have hc := h.arith i
  simp only [arithmetic,Bool.and_eq_true,List.all_eq_true] at hc
  have he := hc.1.2 _ (L.get_mem j)
  have hh : (L.get i).i < (L.get j).i := by rw [index h.chain,index h.chain]; exact hij
  simp only [pair,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
  exact he.1.resolve_left (not_le.mpr hh)

theorem sides {i j : Fin L.length} (hij : i < j) :
    (L.get i).right ≤ (L.get j).tick ∧ (L.get i).tick ≤ (L.get j).left := by
  have he := h.order hij
  simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at he
  exact ⟨time_le he.1.1,time_le he.1.2⟩

theorem adj {i j : Fin L.length} (hij : i.val+1 = j.val) : Adj (L.get i) (L.get j) := by
  have he := h.order (show i < j by omega)
  simp only [ordered,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  have hh : (L.get i).i + 1 = (L.get j).i := by rw [index h.chain,index h.chain,hij]
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := he.2.resolve_left (not_not.mpr hh)
  exact ⟨a,b,c,d⟩

theorem after_eq {i j : Fin L.length} (hij : i.val+1 = j.val) :
    after L (L.get i) = L.get j := by
  rw [after,index h.chain,hij,List.getElem?_eq_getElem j.isLt]
  rfl

theorem face {i j : Fin L.length} (hij : i.val+1 = j.val) {t : ℝ}
    (ht : t ∈ Ioc (L.get i).tick (L.get j).tick) :
    Valid profile (HR (L.get i) (L.get j)) (AR (L.get i) (L.get j)) t := by
  obtain ⟨bs,hb⟩ := (h.ready _ (L.get_mem i)).2.2
  simp only [fits,h.after_eq hij] at hb
  have hw : 0 < (↑((L.get j).z^4 - (L.get i).z^4):ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (h.adj hij).lt (by decide : 4 ≠ 0))
  apply cover_sound (h := HR (L.get i) (L.get j)) (a := AR (L.get i) (L.get j)) profile hw hw hb
  · rw [←time_scaled]
    exact mul_lt_mul_of_pos_left ht.1 Spos
  · rw [←time_scaled]
    exact mul_le_mul_of_nonneg_left ht.2 Spos.le

theorem edges {i j k l : Fin L.length} (hij : i.val+1 = j.val) (hkl : k.val+1 = l.val) :
    corners (L.get i) (L.get j) (L.get k) (L.get l) = true := by
  have he := (h.ready _ (L.get_mem i)).2.1
  simp only [edgeRow,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,id_eq,index h.chain,
    h.after_eq hij] at he
  let p := L.zipWith (corners (L.get i) (L.get j)) L.tail
  have hk : k.val < p.length := by
    simp only [p,List.length_zipWith,List.length_tail]; omega
  have hc := (he.resolve_left (by omega)) p[k.val] (List.getElem_mem hk)
  unfold p at hc
  rw [List.getElem_zipWith,List.getElem_tail] at hc
  have hh : L[k.val+1] = L.get l := by simp only [List.get_eq_getElem,hkl]
  rw [hh] at hc
  exact hc

theorem segment {t : ℝ} (ht : t ∈ unit.dom) :
    ∃ i j : Fin L.length, i.val + 1 = j.val ∧ t ∈ Ioc (L.get i).tick (L.get j).tick := by
  classical
  have h0 : 0 < t := ht.1
  have h1 : t ≤ 1 := ht.2
  have hn : 0 < L.length := of_decide_eq_true (Bool.and_eq_true_iff.mp h.chain).1
  let last : Fin L.length := ⟨L.length-1,by omega⟩
  have hend : (L.get last).tick = 1 := by
    rw [Node.tick,(h.bounds last).last (by rw [index h.chain];dsimp [last];omega),time_ends.2]
  let s := Finset.univ.filter (fun i : Fin L.length => t ≤ (L.get i).tick)
  have hex : s.Nonempty := ⟨last,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hend ▸ h1⟩⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s Fin.val hex
  have he := (Finset.mem_filter.mp hj).2
  have hp : j.val ≠ 0 := by
    intro e
    have hz := (h.bounds j).start (by rw [index h.chain,e])
    rw [Node.tick,hz,time_ends.1] at he
    exact h0.not_ge he
  let i : Fin L.length := ⟨j.val-1,by omega⟩
  have hij : i.val+1 = j.val := by dsimp [i];omega
  refine ⟨i,j,hij,?_,he⟩
  by_contra! hx
  have eh := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
  omega

end Run
end Panels
end Impact.Gap
