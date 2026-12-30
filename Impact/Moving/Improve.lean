import Impact.Moving.Step
/-! Each localization gains a quarter power of the shift length. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax


variable {b : ℝ → ℝ} {c r h C A β R : ℝ}

theorem Flag.center (hb : Flag b) (hr : 0 < r) (hc : win c r ⊆ unit.dom)
    (hh : 0 < h) (h1 : h ≤ r/8) :
    count b c (r/8) h ≤ sq (diff (localize b c r) h) := by
  have hd := hb.step hr hc hh.le h1
  have he : sq (diff (localize b c r) h) =
      ∫ t, (diff (localize b c r) h t)^2 ∂μ := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [hd.off t ht];norm_num
  rw [he]
  apply integral_mono (hb.cost c _ h).ig (hd.nice.power 2).ig
  intro t
  by_cases ht : t ∈ win c (r/8)
  · obtain ⟨ht1,ht2⟩ := cut_center hr ht hh.le h1
    rw [changes,indicator_of_mem ht,(hb.delta _ _).2]
    simp only [diff,localize,ht1,ht2,one_mul,le_refl]
  rw [changes,indicator_of_notMem ht];apply sq_nonneg

def fact (r C A : ℝ) := C*A + lip r*(8/3*(A+lip r))

theorem Flag.local_power (hb : Flag b) (hr : 0 < r) (hc : win c r ⊆ unit.dom)
    (hp : 0 < C) (hT : Test b c r C) (hh : 0 < h) (h1 : h ≤ r/8) (hu : h ≤ 1)
    (hβ : β ≤ 1) (hs : count b c r h ≤ A*h^β) :
    energy (diff (localize b c r) h) ≤ fact r C A * h^(1+β) := by
  have hl := (lip_pos hr).le
  have hy : h ≤ h^β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hu hβ
  refine (hb.local_energy hr hc hp.le hT hh h1).trans ?_
  calc
    _ ≤ C*h*(A*h^β) + lip r*h*(8/3*(A*h^β + lip r*h^β)) :=
      add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add hs (mul_le_mul_of_nonneg_left hy hl)) (by norm_num)) (by positivity))
    _ = _ := by rw [fact,Real.rpow_add hh,Real.rpow_one];ring

def Nested (b : ℝ → ℝ) (c R β : ℝ) : Prop :=
  ∃ r d A : ℝ, 0 < r ∧ r ≤ R ∧ 0 < d ∧ 0 < A ∧
    ∀ h : ℝ, 0 < h → h ≤ d → count b c r h ≤ A*h^β

theorem Flag.start (hb : Flag b) (hR : 0 < R) (c : ℝ) : Nested b c R 0 := by
  refine ⟨R,1,1,hR,le_rfl,zero_lt_one,zero_lt_one,fun h _ _ => ?_⟩
  rw [Real.rpow_zero,mul_one]
  have hu : unit.mass (fun _ => (1:ℝ)) = 1 := by rw [Cell.mass_const,unit_len,mul_one]
  apply le_trans _ hu.le
  apply integral_mono (hb.cost c R h).ig (Nice.const _).ig
  intro t
  by_cases ht : t ∈ win c R
  · rw [changes,indicator_of_mem ht];exact (hb.delta _ _).1
  rw [changes,indicator_of_notMem ht];exact zero_le_one

def Tests (b : ℝ → ℝ) (c R : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ R → ∃ C : ℝ, 0 < C ∧ Test b c r C

theorem Flag.improve (hb : Flag b) (hc : win c R ⊆ unit.dom) (hT : Tests b c R)
    (hβ : 0 ≤ β) (hu : β ≤ 1) (hs : Nested b c R β) : Nested b c R (β+1/4) := by
  obtain ⟨r,d,A,hr,hr',hd,ha,hs⟩ := hs
  have hw := (win_mono hr').trans hc
  obtain ⟨C,hp,ht⟩ := hT r hr hr'
  have hl := lip_pos hr
  have hf : 0 < fact r C A := by unfold fact;positivity
  let e := min d (min (r/8) 1)
  have he : 0 < e := by unfold e;positivity
  have hi (h : ℝ) (hh : 0 < h) (h1 : h ≤ e) :
      Held (diff (localize b c r) h) ∧
      energy (diff (localize b c r) h) ≤ fact r C A*h^(1+β) := by
    obtain ⟨h2,h3,h4⟩ := (le_min_iff.mp h1).imp_right (le_min_iff.mp)
    exact ⟨hb.step hr hw hh.le h3,hb.local_power hr hw hp ht hh h3 h4 hu (hs h hh h2)⟩
  obtain ⟨D,hD,hg⟩ := (hb.local c r).gain hf hβ hi
  exact ⟨r/8,e,D,by positivity,by linarith,he,hD,fun h hh h1 =>
    (hb.center hr hw hh ((le_min_iff.mp (le_min_iff.mp h1).2).1)).trans (hg h hh h1)⟩

theorem Flag.high (hb : Flag b) (hR : 0 < R) (hc : win c R ⊆ unit.dom)
    (hT : Tests b c R) : Nested b c R (5/4) := by
  have hi (n : ℕ) (hn : n ≤ 5) : Nested b c R ((n:ℝ)/4) := by
    induction n with
    | zero => simpa using hb.start hR c
    | succ n ih =>
      push_cast
      rw [add_div]
      exact hb.improve hc hT (by positivity)
        ((div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr (by
          simpa using (show (n:ℝ) ≤ 4 by exact_mod_cast (show n ≤ 4 by omega))))
        (ih (by omega))
  simpa using hi 5 le_rfl

end Impact.Moving
