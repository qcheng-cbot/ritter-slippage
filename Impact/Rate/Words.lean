import Impact.Rate.Equivalent
/-! If a prescribed ordered word cannot be read after deleting a null
set, a greedy reading gives a one-sided block decomposition. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {M : ℕ} {v : ℝ → ℝ} {S : Set ℝ} {f : Fin M → Bool} {n : ℕ} {t u : ℝ}

def letter (f : Fin M → Bool) (v : ℝ → ℝ) (i : ℕ) (t : ℝ) : Prop :=
  ∃ hi : i < M, if f ⟨i,hi⟩ then 0 < v t else v t < 0

def prefixAt (S : Set ℝ) (v : ℝ → ℝ) (f : Fin M → Bool) (t : ℝ) (n : ℕ) :=
  ∃ x : ℕ → ℝ, (∀ i < n, x i ∈ Ioo (0:ℝ) 1 ∧ x i ∈ S ∧
    letter f v i (x i) ∧ x i < t) ∧ ∀ i j, i < j → j < n → x i < x j

theorem empty_prefix (S : Set ℝ) (v : ℝ → ℝ) (f : Fin M → Bool) (t : ℝ) :
    prefixAt S v f t 0 :=
  ⟨fun _ => 0,fun i h => False.elim (Nat.not_lt_zero i h),
    fun _ j _ h => False.elim (Nat.not_lt_zero j h)⟩

theorem prefixAt.mono (h : prefixAt S v f t n) (htu : t ≤ u) : prefixAt S v f u n := by
  obtain ⟨x,hx,hm⟩ := h
  refine ⟨x,fun i hi => ?_,hm⟩
  obtain ⟨h0,h1,h2,h3⟩ := hx i hi
  exact ⟨h0,h1,h2,h3.trans_le htu⟩

theorem prefixAt.push (h : prefixAt S v f t n) (ht : t ∈ Ioo (0:ℝ) 1) (hs : t ∈ S)
    (hl : letter f v n t) (htu : t < u) : prefixAt S v f u (n+1) := by
  obtain ⟨x,hx,hm⟩ := h
  refine ⟨fun i => if i < n then x i else t,?_,?_⟩
  · intro i hi
    dsimp only
    split
    next h' =>
      obtain ⟨h0,h1,h2,h3⟩ := hx i h'
      exact ⟨h0,h1,h2,h3.trans htu⟩
    next h' =>
      have : i = n := by omega
      subst i
      exact ⟨ht,hs,hl,htu⟩
  intro i j hij hj
  have hi : i < n := by omega
  dsimp only
  rw [if_pos hi]
  split
  · exact hm i j hij (by assumption)
  exact (hx i hi).2.2.2

theorem prefixAt.done (h : prefixAt S v f t M) :
    ∃ y : Fin M → ℝ, StrictMono y ∧ ∀ i, y i ∈ Ioo (0:ℝ) 1 ∧ y i ∈ S ∧
      if f i then 0 < v (y i) else v (y i) < 0 := by
  obtain ⟨x,hx,hm⟩ := h
  refine ⟨fun i => x i.val,fun _ j hij => hm _ _ hij j.isLt,fun i => ?_⟩
  obtain ⟨h0,h1,⟨_,h2⟩,_⟩ := hx i i.isLt
  exact ⟨h0,h1,h2⟩

theorem reading (h : ∀ t, ¬prefixAt S v f t M) :
    ∃ b : ℝ → Fin M, Monotone b ∧ ∀ t ∈ Ioo (0:ℝ) 1, t ∈ S →
      letter f v (b t) t → ∀ u, t < u → b t < b u := by
  classical
  let k t := Nat.findGreatest (prefixAt S v f t) M
  have hg (t : ℝ) : prefixAt S v f t (k t) :=
    Nat.findGreatest_spec (Nat.zero_le M) (empty_prefix S v f t)
  have hk (t : ℝ) : k t < M :=
    lt_of_le_of_ne (Nat.findGreatest_le M) (fun he => h t (Eq.mp (congrArg (prefixAt S v f t) he) (hg t)))
  refine ⟨fun t => ⟨k t,hk t⟩,fun t u htu => ?_,fun t ht hs hl u htu => ?_⟩
  · exact Nat.le_findGreatest (hk t).le ((hg t).mono htu)
  exact Nat.le_findGreatest (Nat.succ_le_of_lt (hk t)) ((hg t).push ht hs hl htu)

end Impact.Rate

