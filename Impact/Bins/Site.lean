import Impact.Bins.Window
/-! The site is an interval consisting of finitely many adjacent
equal bins. Single common parameters witness every duration bound. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

def bin (l h : ℝ) (hh : 0 < h) (i : ℕ) : Cell :=
  ⟨l+i*h,l+(i+1:ℝ)*h,by linarith only [hh]⟩

@[simp] theorem bin_len (l h : ℝ) (hh : 0 < h) (i : ℕ) :
    (bin l h hh i).len = h := by unfold Cell.len bin;simp;ring

structure Shape (ε A B e p : ℝ) : Prop extends Profile ε A B e p where
  cap : A+B < 8
  curve : (A+B-4*Real.sqrt (A*B))*(A+B) = 2*Real.sqrt (A*B)

def Together (C : Cell) (v : ℝ → ℝ) (k A B e p : ℝ) :=
  C.len*(p-e) < time C v (k*A) e ∧ C.len*(1-p-e) < time C (-v) (k*B) e

def Site (v : ℝ → ℝ) (k : ℝ) (N : ℕ) (ε η : ℝ) : Prop :=
  ∃ l h : ℝ, ∃ hh : 0 < h, ∃ A B e p : ℝ,
    0 ≤ l ∧ l+N*h ≤ 1 ∧ N*h < ε ∧ η < h ∧ η < A ∧ η < B ∧
    η < p-e ∧ η < 1-p-e ∧ Shape ε A B e p ∧
    ∀ i : Fin N, Together (bin l h hh i) v k A B e p

variable {v : ℝ → ℝ} {k ε η η' l h c r : ℝ} {N : ℕ}

theorem Site.mono (h : Site v k N ε η) (he : η' ≤ η) : Site v k N ε η' := by
  obtain ⟨l,d,hd,a,b,e,p,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  exact ⟨l,d,hd,a,b,e,p,h1,h2,h3,he.trans_lt h4,he.trans_lt h5,he.trans_lt h6,
    he.trans_lt h7,he.trans_lt h8,h9,h10⟩

theorem bin_inside (h0 : 0 ≤ l) (h1 : l+N*h ≤ 1) (hh : 0 < h) (i : Fin N) :
    (bin l h hh i).dom ⊆ unit.dom := by
  intro t ht
  change l+(i.val:ℝ)*h < t ∧ t ≤ l+(i.val+1:ℝ)*h at ht
  have hi : (i.val+1:ℝ) ≤ N := by exact_mod_cast i.isLt
  exact ⟨lt_of_le_of_lt (by change 0 ≤ l+_ ;positivity) ht.1,
    ht.2.trans ((add_le_add_left (mul_le_mul_of_nonneg_right hi hh.le) _).trans h1)⟩

theorem fill (hε : 0 < ε) (hr : 0 < r) (hu : Moving.win c r ⊆ unit.dom) (N : ℕ) :
    ∃ h, ∃ hh : 0 < h, 0 ≤ c ∧ c+N*h ≤ 1 ∧ N*h < ε ∧
      ∀ i : Fin N, (bin c h hh i).dom ⊆ Moving.win c r := by
  let h := min r ε / ((N:ℝ)+1)
  have hh : 0 < h := by unfold h;positivity
  have hl : ((N:ℝ)+1)*h = min r ε := mul_div_cancel₀ _ (by positivity)
  have hm : (N:ℝ)*h < min r ε := by linarith only [hl,hh]
  obtain ⟨hb,hb'⟩ := lt_min_iff.mp hm
  have hw : c+N*h ∈ Moving.win c r := ⟨by linarith [show 0 ≤ (N:ℝ)*h by positivity], by linarith only [hb]⟩
  refine ⟨h,hh,le_of_lt (hu (Phase.center hr c)).1,(hu hw).2,hb',?_⟩
  intro i t ht
  change c+(i.val:ℝ)*h < t ∧ t ≤ c+(i.val+1:ℝ)*h at ht
  have hi : (i.val+1:ℝ) ≤ N := by exact_mod_cast i.isLt
  exact ⟨by linarith only [hr,ht.1,show 0 ≤ (i.val:ℝ)*h by positivity],
    by linarith only [hb,ht.2,mul_le_mul_of_nonneg_right hi hh.le]⟩

end Impact.Bins

