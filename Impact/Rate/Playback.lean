import Impact.Rate.Lower
/-! One continuous buy pulse and one continuous sell pulse on each
uniform cell give at most twice as many one-sided blocks as cells. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def turn (C : Cell) (w : Mix) := C.a+C.len*w.buy.d
def piece (C : Cell) (w : Mix) (t : ℝ) : ℕ := if t ≤ turn C w then 0 else 1

variable {n M : ℕ} {r t u : ℝ} {C : Cell} {w : Mix}

theorem piece_order (C : Cell) (w : Mix) (htu : t ≤ u) : piece C w t ≤ piece C w u := by
  unfold piece
  split_ifs <;> first | decide | linarith

theorem piece_bound (C : Cell) (w : Mix) (t : ℝ) : piece C w t ≤ 1 := by
  unfold piece;split <;> decide

theorem left_nonneg (hr : 0 < r) (ht : t ≤ turn C w) : 0 ≤ localRate r C w t := by
  unfold localRate
  rw [pulse_zero hr (c:=C) (w:=w.sell) (a:=C.a+C.len*w.buy.d) (fun hh => hh.1.not_ge ht)]
  simpa using sq_nonneg (pulse r C.a C w.buy t)

theorem right_nonpos (hr : 0 < r) (ht : ¬t ≤ turn C w) : localRate r C w t ≤ 0 := by
  unfold localRate
  rw [pulse_zero hr (c:=C) (w:=w.buy) (a:=C.a) (fun hh => ht hh.2)]
  simp [sq_nonneg]

theorem piece_sign (hr : 0 < r) (hp : piece C w t = piece C w u) :
    0 ≤ localRate r C w t * localRate r C w u := by
  unfold piece at hp
  split_ifs at hp with ht hu hu
  · exact mul_nonneg (left_nonneg hr ht) (left_nonneg hr hu)
  all_goals first | contradiction | exact mul_nonneg_of_nonpos_of_nonpos (right_nonpos hr ht) (right_nonpos hr hu)

theorem at_play (p : Grid (Fin n)) (w : Fin n → Mix)
    (hr : 0 < r) {i : Fin n} (ht : t ∈ (p.cell i).dom) :
    p.play w r t = localRate r (p.cell i) (w i) t := by
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ hji
  exact (local_rate hr _ _).2.1 t (fun h => hji ((p.cover t (p.inside i ht)).unique h ht))

theorem index_order (hn : 0 < n) {i j : Fin n}
    (ht : t ∈ ((Tiles.uniform unit n hn).cell i).dom)
    (hu : u ∈ ((Tiles.uniform unit n hn).cell j).dom) (htu : t ≤ u) : i ≤ j := by
  by_contra! h
  have hh : ((Tiles.uniform unit n hn).cell j).b ≤ ((Tiles.uniform unit n hn).cell i).a := by
    have hp : ((j.val+1:ℕ):ℝ) ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    exact add_le_add_left (mul_le_mul_of_nonneg_right hp (div_nonneg unit.pos.le
      (by positivity : (0:ℝ) ≤ n))) unit.a
  exact ht.1.not_ge (htu.trans (hu.2.trans hh))

theorem play_blocks (hn : 0 < n) (hM : 2*n ≤ M) (w : Fin n → Mix) (hr : 0 < r) :
    Bins.Blocks ((Tiles.uniform unit n hn).play w r) M := by
  let p := Tiles.uniform unit n hn
  have hx (t : ℝ) : ∃ i : Fin n, t ∈ unit.dom → t ∈ (p.cell i).dom := by
    by_cases h : t ∈ unit.dom
    · exact ⟨(p.cover t h).choose,fun _ => (p.cover t h).choose_spec.1⟩
    exact ⟨⟨0,hn⟩,fun hh => (h hh).elim⟩
  choose i hi using hx
  let j := fun t => piece (p.cell (i t)) (w (i t)) t
  have hj (t : ℝ) : j t ≤ 1 := piece_bound _ _ _
  let b : ℝ → Fin M := fun t => ⟨2*(i t).val+j t,by have := hj t;have := (i t).isLt;omega⟩
  refine ⟨unit.dom,b,ae_restrict_mem unit.meas,?_,?_⟩
  · intro x hx y hy hxy
    have ho := index_order hn (hi x hx) (hi y hy) hxy
    change 2*(i x).val+j x ≤ 2*(i y).val+j y
    rcases ho.eq_or_lt with he|he
    · unfold j;rw [he];exact Nat.add_le_add_left (piece_order _ _ hxy) _
    have := hj x
    omega
  intro x hx y hy he
  have hh : 2*(i x).val+j x = 2*(i y).val+j y := congrArg Fin.val he
  have h1 := hj x
  have h2 := hj y
  have hi' : i x=i y := by omega
  have hj' : j x=j y := by omega
  rw [at_play p w hr (hi x hx),at_play p w hr (hi y hy),hi']
  unfold j at hj'
  rw [hi'] at hj'
  exact piece_sign hr hj'

end Impact.Rate

