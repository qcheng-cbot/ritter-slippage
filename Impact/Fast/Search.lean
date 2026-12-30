import Impact.Fast.Match
/-! Run one finite search for each guess. The final score always uses
the actual counts of the survivor, even for a mismatched branch. -/
namespace Impact.Fast
open Net Numeric
variable {k M : ℕ}

abbrev Record (k M : ℕ) := Tag (N k) M × Key k (Fees.allowance M)

def record (k : ℕ) (g : Pair M) (p : ℕ) (u : State k M) : Record k M :=
  (stats p u, (Fees.program k g).key (Fees.allowance M) p u)

def seed (M : ℕ) : Letter M := ((0,0),0,0)

def stage (k : ℕ) (g : Pair M) := DP.run (alphabet M) (seed M) (record k g)

def finalists (k M : ℕ) : List (State k M) :=
  (pairs M).flatMap fun g => stage k g (N k)

def peakList {α : Type} (f : α → ℚ) : List α → ℚ
  | [] => 0
  | x :: xs => max (f x) (peakList f xs)

def search (k M p : ℕ) : ℚ :=
  peakList (fun u => qValue (encode u) p) (finalists k M)

theorem peak_spec {α : Type} (f : α → ℚ) (l : List α) (x : ℝ) :
    (peakList f l : ℝ) ≤ x ↔ 0 ≤ x ∧ ∀ u ∈ l, (f u:ℝ) ≤ x := by
  induction l with
  | nil => simp [peakList]
  | cons a l ih =>
    rw [peakList,Rat.cast_max,max_le_iff,ih]
    simp only [List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem peak_dominates (k M p : ℕ) : 0 ≤ (search k M p:ℝ) ∧
    ∀ u ∈ finalists k M, (qValue (encode u) p:ℝ) ≤ search k M p :=
  (peak_spec _ _ _).1 le_rfl

theorem stable (k : ℕ) (g : Pair M) :
    DP.Stable (record k g) label (Fees.program k g).A (Fees.spec k g).J (delta k) := by
  constructor
  intro p _ u v w h
  exact ⟨stats_stable p u v w (congrArg Prod.fst h),
    (Fees.spec k g).stable p u v w (congrArg Prod.snd h)⟩

theorem survives (g : Pair M) (w : State k M) (hw : Valid (encode w)) (hg : Fits g w) :
    let m := equal (N k) (N_pos k)
    let y := book (encode w) hw
    ∃ u ∈ finalists k M, ∃ hu : Valid (encode u),
      m.A (book (encode u) hu) ≤ m.A y + (N k:ℝ) * delta k ∧
      m.B (book (encode u) hu) = m.B y ∧
      m.J (book (encode u) hu) ≤ m.J y + (N k:ℝ) * delta k := by
  obtain ⟨u,hm,hl,ha,hj⟩ := DP.cover (alphabet M) (seed M) (record k g)
    every_letter (stable k g) w
  have hu := valid_label hl hw
  have h := fits_label hl hg
  rw [Fees.exactE h hu, Fees.exactE hg hw] at ha
  rw [Fees.exactJ h hu, Fees.exactJ hg hw] at hj
  exact ⟨u,List.mem_flatMap.mpr ⟨g,every_pair _,hm⟩,hu,ha,
    (Fees.exactB h hu).trans (Fees.exactB hg hw).symm,hj⟩

theorem price_le_search {p : ℕ} (hp : 0 < p) {u : State k M}
    (hm : u ∈ finalists k M) (hu : Valid (encode u)) :
    (equal (N k) (N_pos k)).price (book (encode u) hu) ≤ (search k M p:ℝ)+1/p := by
  have hh := qValue_good (N_pos k) (encode u) p hp
  rw [value,dif_pos hu] at hh
  linarith only [(abs_le.mp hh).1,(peak_dominates k M p).2 u hm]

theorem search_upper (k M : ℕ) {p : ℕ} (hp : 0 < p) :
    (search k M p:ℝ) ≤ threshold + 1/p := by
  apply (peak_spec _ _ _).2
  refine ⟨add_nonneg threshold_nn (by positivity),?_⟩
  intro u _
  have hv : value (N_pos k) (encode u) ≤ threshold :=
    (Finset.le_sup' (value (N_pos k)) (Finset.mem_univ (encode u))).trans
      (table_le _ _ _)
  linarith only [hv,(abs_le.mp (qValue_good (N_pos k) (encode u) p hp)).2]

end Impact.Fast
