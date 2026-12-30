import Impact.Floor.Optimum
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice Relax
variable {n : ℕ} {a b : ℝ} {p : Grid (Fin n)}

theorem combine (h : Portion a b) (u v : Mix) :
    ∃ w : Mix, w.x = a*u.x+b*v.x ∧ w.z = a*u.z+b*v.z ∧
      w.cost ≤ a*u.cost+b*v.cost := by
  let M := max u.buy.z u.sell.z
  let N := max v.buy.z v.sell.z
  have hl := h.hull u.buy v.buy (show u.buy.z ≤ M from le_max_left _ _)
    (show v.buy.z ≤ N from le_max_left _ _)
  have hr := h.hull u.sell v.sell (show u.sell.z ≤ M from le_max_right _ _)
    (show v.sell.z ≤ N from le_max_right _ _)
  have he : Both (max M N) 1
      (a*u.buy.q+b*v.buy.q) (a*u.buy.p+b*v.buy.p) (a*u.buy.e+b*v.buy.e)
      (a*u.sell.q+b*v.sell.q) (a*u.sell.p+b*v.sell.p) (a*u.sell.e+b*v.sell.e) := by
    refine ⟨zero_lt_one,hl,hr,?_⟩
    intro x y
    have hs (w : Mix) : spent x w.buy.q w.buy.p + spent y w.sell.q w.sell.p ≤ 1 :=
      (add_le_add (side_spent _ _) (side_spent _ _)).trans w.space
    have h1 := mul_le_mul_of_nonneg_left (hs u) h.left
    have h2 := mul_le_mul_of_nonneg_left (hs v) h.right
    unfold spent at h1 h2 ⊢
    linarith only [h1,h2,h.sum]
  obtain ⟨hx,hz,ha,hb⟩ := he.match_all
  refine ⟨he.mix,?_,?_,?_⟩
  · rw [one_mul] at hx; rw [hx]; unfold Mix.x; ring
  · rw [one_mul] at hz; rw [hz]; unfold Mix.z; ring
  · change he.mix.a+he.mix.b ≤ a*(u.a+u.b) + b*(v.a+v.b)
    have h1 := add_le_add ha hb.le
    change _ ≤ a*(u.buy.e+u.sell.e+(u.buy.p+u.sell.p))+
      b*(v.buy.e+v.sell.e+(v.buy.p+v.sell.p))
    linarith only [h1]

def net (p : Grid (Fin n)) (v : Fin n → Mix) := ∑ i, (p.cell i).len*(v i).x

def pairCost (p : Grid (Fin n)) (u v : Fin n → Mix) := p.mat (readX u) (readZ v)
theorem own (p : Grid (Fin n)) (u : Fin n → Mix) : pairCost p u u=p.J u := rfl

def merge (h : Portion a b) (u v : Fin n → Mix) : Fin n → Mix :=
  fun i => (combine h (u i) (v i)).choose

theorem merged (h : Portion a b) (u v : Fin n → Mix) (i : Fin n) :
    (merge h u v i).x=a*(u i).x+b*(v i).x ∧
    (merge h u v i).z=a*(u i).z+b*(v i).z ∧
    (merge h u v i).cost≤a*(u i).cost+b*(v i).cost := (combine h (u i) (v i)).choose_spec

theorem net_merge (h : Portion a b) (u v : Fin n → Mix) :
    net p (merge h u v)=a*net p u+b*net p v := by
  unfold net
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(merged h u v i).1]
  ring

theorem D_merge (h : Portion a b) (u v : Fin n → Mix) :
    p.D (merge h u v) ≤ a*p.D u+b*p.D v := by
  unfold Tiles.D
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (merged h u v i).2.2 (p.cell i).pos.le]

theorem left_merge (h : Portion a b) (u v w : Fin n → Mix) :
    pairCost p (merge h u v) w = a*pairCost p u w+b*pairCost p v w := by
  unfold pairCost Tiles.mat
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold readX
  rw [(merged h u v i).1]
  ring

theorem right_merge (h : Portion a b) (u v w : Fin n → Mix) :
    pairCost p w (merge h u v) = a*pairCost p w u+b*pairCost p w v := by
  unfold pairCost Tiles.mat
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold readZ
  rw [(merged h u v j).2.1]
  ring

theorem fixed (p : Grid (Fin n)) (z : ℝ) : net p (fun _ => single z) = z*|z| := by
  simp only [net,(single_fields _).1,← Finset.sum_mul,p.sum_len,unit_len,one_mul]

end Impact.Floor
