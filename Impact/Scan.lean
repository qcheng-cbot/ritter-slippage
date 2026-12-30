import Impact.Table
/-!
A streaming search. The recursion depth follows the number of coordinates.
The exponentially large finite type is never materialized. Correctness of
enumeration is expressed by the universal property of an upper bound.
-/
namespace Impact.Numeric

structure Scan (α : Type) where
  run : (α → ℚ) → ℚ → ℚ
  spec : ∀ f a r, run f a ≤ r ↔ a ≤ r ∧ ∀ x, f x ≤ r

namespace Scan
variable {α β : Type}

def prod (a : Scan α) (b : Scan β) : Scan (α × β) where
  run f t := a.run (fun x => b.run (fun y => f (x,y)) t) t
  spec f t r := by
    simp only [a.spec,b.spec,Prod.forall]
    exact ⟨fun h => ⟨h.1,fun x => (h.2 x).2⟩,fun h => ⟨h.1,fun x => ⟨h.1,h.2 x⟩⟩⟩

def image (a : Scan α) (e : α → β) (he : Function.Surjective e) : Scan β where
  run f := a.run (f ∘ e)
  spec f t r := by
    rw [a.spec]
    refine and_congr_right fun _ => ⟨?_,fun h x => h (e x)⟩
    intro h y
    obtain ⟨x,rfl⟩ := he y
    exact h x

def rangeLoop {n : ℕ} (f : Fin n → ℚ) (m : ℕ) (h : m ≤ n) (t : ℚ) : ℚ :=
  match m with
  | 0 => t
  | k+1 => rangeLoop f k (Nat.le_of_succ_le h) (max t (f ⟨k,h⟩))

theorem range_spec {n : ℕ} (f : Fin n → ℚ) (m : ℕ) (h : m ≤ n) (t r : ℚ) :
    rangeLoop f m h t ≤ r ↔ t ≤ r ∧ ∀ x, x.val < m → f x ≤ r := by
  induction m generalizing t with
  | zero => simp [rangeLoop]
  | succ m ih =>
    rw [rangeLoop,ih,max_le_iff]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,fun x hx => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with e|e
      · have he : x = ⟨m,h⟩ := Fin.ext e
        rwa [he]
      · exact c _ e
    · rintro ⟨a,b⟩
      exact ⟨⟨a,b ⟨m,h⟩ (Nat.lt_succ_self m)⟩,fun x hx => b x (Nat.lt_succ_of_lt hx)⟩

def fin (n : ℕ) : Scan (Fin n) where
  run f := rangeLoop f n le_rfl
  spec f t r := by
    rw [range_spec]
    exact and_congr_right fun _ => ⟨fun h x => h x x.isLt,fun h x _ => h x⟩

def funcs (a : Scan α) : (n : ℕ) → Scan (Fin n → α)
  | 0 => ⟨fun f t => max t (f Fin.elim0), by
      intro f t r
      rw [max_le_iff]
      exact and_congr_right fun _ => ⟨fun h x => by rwa [Subsingleton.elim x Fin.elim0],
        fun h => h _⟩⟩
  | n+1 => (a.prod (funcs a n)).image (fun u => Fin.cons u.1 u.2) (by
      intro v
      exact ⟨(v 0,Fin.tail v), Fin.cons_self_tail v⟩)

def codes (n M : ℕ) : Scan (Net.Code n M) :=
  let v := (fin (M+1)).funcs n
  let s := v.prod v
  s.prod s

theorem maximum [Fintype α] [Nonempty α] (a : Scan α) (f : α → ℚ) (hf : ∀ x, 0 ≤ f x) :
    a.run f 0 = Finset.univ.sup' Finset.univ_nonempty f := by
  let s := Finset.univ.sup' Finset.univ_nonempty f
  have hb : ∀ x, f x ≤ s := fun x => Finset.le_sup' f (Finset.mem_univ x)
  refine le_antisymm ((a.spec f 0 s).2 ?_) ?_
  · obtain ⟨x⟩ := ‹Nonempty α›
    exact ⟨(hf x).trans (hb x), hb⟩
  · exact Finset.sup'_le _ _ (fun x _ => ((a.spec f 0 _).1 le_rfl).2 x)

end Scan
end Impact.Numeric

