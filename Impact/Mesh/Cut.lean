import Impact.Mesh.Ident
/-! A shifted lattice covering the unit interval has two extra end
pieces. Clamping its knots gives a partition with the same indices. -/
noncomputable section
open Set
namespace Impact.Mesh
open Phase Relax
variable {n : ℕ} {a h : ℝ} {x : ℝ → ℝ}

def span (hh : 0 < h) (a : ℝ) : Cell := ⟨-a,1+h-a,by linarith⟩

theorem final_node (hn : Step n h) (a : ℝ) : node h a ((n:ℤ)+1) = 1+h-a := by
  rw [node_add,node,Int.cast_natCast,hn.eq]
  ring

def wide (hn : Step n h) (a : ℝ) : Tiles (span hn.pos a) (Fin (n+1)) :=
  Tiles.chain _ _ (fun i => node h a i) (by simp [node,span])
    (by simpa [span] using final_node hn a)
    (by intro i _;simp only [Nat.cast_add,Nat.cast_one,node_add];exact lt_add_of_pos_right _ hn.pos)

theorem wide_eq (hn : Step n h) (a : ℝ) (i : Fin (n+1)) :
    (wide hn a).cell i = tile hn.pos a i := by
  simp only [wide,Tiles.chain,tile,Nat.cast_succ]

theorem stop_lt (hu : a < h) (hp : 0 < a) (hn : Step n h) (i : ℕ) (hi : i < n+1) :
    stop (node h a i) < stop (node h a (↑i+1)) := by
  have h0 : node h a i < 1 := by
    have hv : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
    rw [node,Int.cast_natCast]
    linarith only [mul_le_mul_of_nonneg_right hv hn.pos.le,hn.eq,hp]
  have h1 : 0 < node h a (↑i+1) := by
    rw [node_add,node,Int.cast_natCast]
    linarith only [hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hn.pos.le]
  rw [stop,stop,min_eq_right h0.le,max_eq_right (le_min zero_le_one h1.le)]
  apply max_lt
  · exact lt_min zero_lt_one h1
  · rw [node_add]
    exact lt_min h0 (lt_add_of_pos_right _ hn.pos)

def trim (hn : Step n h) (ha : 0 < a) (hb : a < h) : Grid (Fin (n+1)) :=
  Tiles.chain _ _ (fun i => stop (node h a i))
    (by simp [node,stop,unit,(neg_nonpos.mpr ha.le)])
    (by
      simp only [Nat.cast_add,Nat.cast_one]
      rw [final_node hn,stop,min_eq_left (by linarith),max_eq_right zero_le_one]
      rfl)
    (by intro i hi;simp only [Nat.cast_add,Nat.cast_one]; exact stop_lt hb ha hn i hi)

theorem cut_lo (hn : Step n h) (ha : 0 < a) (hb : a < h) (i : Fin (n+1)) :
    ((trim hn ha hb).cell i).a = stop (node h a i) := rfl

theorem cut_hi (hn : Step n h) (ha : 0 < a) (hb : a < h) (i : Fin (n+1)) :
    ((trim hn ha hb).cell i).b = stop (node h a ((i:ℤ)+1)) := by
  simp only [trim,Tiles.chain,Nat.cast_succ]

theorem shrink (hn : Step n h) (ha : 0 < a) (hb : a < h) :
    Trim (wide hn a) (trim hn ha hb) h := by
  constructor
  · intro i
    rw [wide_eq,tile_len]
  · intro i
    rw [wide_eq]
    apply Ioc_subset_Ioc
    · rw [cut_lo,stop]
      have he := node_hi hn ha.le (show (i:ℤ) ≤ n by omega)
      exact le_max_of_le_right (le_min he le_rfl)
    · rw [cut_hi,stop]
      have he := node_lo hn.pos hb.le (show (1:ℤ) ≤ (i:ℤ)+1 by omega)
      exact max_le he (min_le_right _ _)
  · refine ⟨{0,Fin.last n},by exact (Finset.card_insert_le _ _).trans (by simp),?_⟩
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    have hl : 1 ≤ (i:ℤ) := by
      have h0 : i.val ≠ 0 := fun e => hi.1 (Fin.ext e)
      omega
    have hu : (i:ℤ)+1 ≤ n := by
      have h1 : i.val ≠ n := fun e => hi.2 (Fin.ext e)
      omega
    have he := node_mono hn.pos a (show (i:ℤ) ≤ (i:ℤ)+1 by omega)
    have hw := node_lo hn.pos hb.le hl
    have hv := node_hi hn ha.le hu
    rw [wide_eq]
    simp only [trim,Tiles.chain,tile,Nat.cast_succ,stop_in hw (he.trans hv),
      stop_in (hw.trans he) hv]

end Impact.Mesh
