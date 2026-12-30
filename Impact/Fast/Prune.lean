import Impact.Basic
/-! List-based dynamic programming. The thinning rule only needs an
equality test on keys. In particular no word optimization oracle is used. -/
namespace Impact.Fast
abbrev Word (n : ℕ) (α : Type) := Fin n → α

namespace DP
variable {α β γ : Type} {n : ℕ} [DecidableEq β]

def thin (key : α → β) : List α → List α
  | [] => []
  | a :: l =>
    let tails := thin key l
    if key a ∈ tails.map key then tails else a :: tails

theorem distinct (key : α → β) (l : List α) : ((thin key l).map key).Nodup := by
  induction l with
  | nil => simp [thin]
  | cons a l ih =>
    rw [thin]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem kept (key : α → β) (l : List α) (x : α) (h : x ∈ l) :
    ∃ y ∈ thin key l, key y = key x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [thin]
    rcases List.mem_cons.mp h with rfl|h
    · split
      next hx => exact List.mem_map.mp hx
      next => exact ⟨x,List.mem_cons_self, rfl⟩
    obtain ⟨y,hy,he⟩ := ih h
    refine ⟨y,?_,he⟩
    split
    · exact hy
    · exact List.mem_cons_of_mem a hy

variable (letters : List α) (seed : α) (key : ℕ → Word n α → β)

def put (p : ℕ) (w : Word n α) (x : α) : Word n α :=
  fun i => if i.val = p then x else w i

def expand (p : ℕ) (l : List (Word n α)) :=
  (l ×ˢ letters).map (fun u => put p u.1 u.2)

def run : ℕ → List (Word n α)
  | 0 => [fun _ => seed]
  | p+1 => thin (key (p+1)) (expand letters p (run p))

theorem count [Fintype β] [Nonempty β] (p : ℕ) :
    (run letters seed key p).length ≤ Fintype.card β := by
  cases p with
  | zero => exact Fintype.card_pos
  | succ p =>
    rw [run]
    simpa only [List.length_map] using
      (distinct (key (p+1)) (expand letters p (run letters seed key p))).length_le_card

theorem candidates [Fintype β] [Nonempty β] (p : ℕ) :
    (expand letters p (run letters seed key p)).length ≤ Fintype.card β * letters.length := by
  rw [expand,List.length_map,List.length_product]
  exact Nat.mul_le_mul_right _ (count letters seed key p)

def splice (p : ℕ) (u v : Word n α) : Word n α :=
  fun i => if i.val < p then u i else v i

theorem step (p : ℕ) (hp : p < n) (u w : Word n α) :
    splice (p+1) (put p u (w ⟨p,hp⟩)) w = splice p u w := by
  ext i
  by_cases hi : i.val = p
  · have he : i = ⟨p,hp⟩ := Fin.ext hi
    subst i
    simp [put,splice]
  · have he : i.val < p+1 ↔ i.val < p := by omega
    simp [put,splice,he,hi]

/-- A collision can be used with any common continuation. The tag is
preserved exactly. The two costs may increase by at most δ each. -/
structure Stable (key : ℕ → Word n α → β) (tag : Word n α → γ)
    (A J : Word n α → ℝ) (δ : ℝ) : Prop where
  le : ∀ p, p ≤ n → ∀ u v w, key p u = key p v →
    let a := splice p u w
    let b := splice p v w
    tag a = tag b ∧ A a ≤ A b + δ ∧ J a ≤ J b + δ

theorem cover (all : ∀ x, x ∈ letters) {tag : Word n α → γ} {A J : Word n α → ℝ}
    {δ : ℝ} (h : Stable key tag A J δ) (w : Word n α) :
    ∃ u ∈ run letters seed key n, tag u = tag w ∧
      A u ≤ A w + n * δ ∧ J u ≤ J w + n * δ := by
  have H (p : ℕ) (hp : p ≤ n) : ∃ u ∈ run letters seed key p,
      tag (splice p u w) = tag w ∧
      A (splice p u w) ≤ A w + p * δ ∧ J (splice p u w) ≤ J w + p * δ := by
    induction p with
    | zero =>
      refine ⟨fun _ => seed,List.mem_cons_self,?_⟩
      have hh : splice 0 (fun _ => seed) w = w := by ext; simp [splice]
      simp [hh]
    | succ p ih =>
      obtain ⟨u,hu,ht,ha,hj⟩ := ih (Nat.le_of_succ_le hp)
      let x := w ⟨p,hp⟩
      have hm : put p u x ∈ expand letters p (run letters seed key p) :=
        List.mem_map.mpr ⟨(u,x),List.mem_product.mpr ⟨hu,all _⟩,rfl⟩
      obtain ⟨v,hv,hk⟩ := kept (key (p+1)) _ _ hm
      have hs := h.le _ hp v (put p u x) w hk
      dsimp only [x] at hs
      rw [step] at hs
      rw [run]
      exact ⟨v,hv,hs.1.trans ht,by push_cast; linarith only [ha,hs.2.1],
        by push_cast; linarith only [hj,hs.2.2]⟩
  obtain ⟨u,hu,hh⟩ := H n le_rfl
  rw [show splice n u w = u by ext i; simp [splice,i.isLt]] at hh
  exact ⟨u,hu,hh⟩

end DP
end Impact.Fast
