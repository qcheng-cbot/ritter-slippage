import Impact.Weave.Weights
/-! An O(n⁻²) rounding error with the original integer grid. -/
noncomputable section
namespace Impact.Weave
open Ritter Mesh Phase Net
variable {n M : ℕ} {δ : ℝ}

theorem accurate_book (hn : 0 < n) {w : Fin n → Mix} (hw : Normal w)
    (hd : (3*(n:ℝ)+5)*tick M ≤ δ^2) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ c : Code n M, ∃ hc : Valid c,
      count c.1 ≤ M ∧ count c.2 ≤ M ∧
      let u := book c hc
      (equal n hn).A u ≤ (equal n hn).A w ∧
      (equal n hn).B u ≤ (equal n hn).B w ∧
      (equal n hn).J u - (equal n hn).J w ≤ 2*δ^2 + 8/3*δ*(equal n hn).B w := by
  let l := fun i => (w i).buy
  let r := fun i => (w i).sell
  have hl : Pool l := ⟨hw.1,fun i => (w i).buy_le⟩
  have hr : Pool r := ⟨hw.2,fun i => (w i).sell_le⟩
  let c : Code n M := (pack M l hl,pack M r hr)
  have hc : Valid c := fun i => floor_pair M (l i).dn (r i).dn (w i).space
  let u := book c hc
  have L (i : Fin n) : (u i).buy.p ≤ (w i).buy.p ∧ (u i).buy.e ≤ (w i).buy.e ∧
      |(u i).buy.p - (w i).buy.p| ≤ δ^2 ∧ |(u i).buy.q - (w i).buy.q| ≤ δ ∧ (u i).buy.q ≤ 1 :=
    pack_control hl hr hd h0 h1 i
  have R (i : Fin n) : (u i).sell.p ≤ (w i).sell.p ∧ (u i).sell.e ≤ (w i).sell.e ∧
      |(u i).sell.p - (w i).sell.p| ≤ δ^2 ∧ |(u i).sell.q - (w i).sell.q| ≤ δ ∧ (u i).sell.q ≤ 1 :=
    pack_control hr hl hd h0 h1 i
  refine ⟨c,hc,pack_fits M hl,pack_fits M hr,?_,?_,weighted_fee h0 ?_ ?_ ?_⟩
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add (L i).2.1 (R i).2.1) (Cell.pos _).le
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add (L i).1 (R i).1) (Cell.pos _).le
  · intro i
    apply abs_le.mpr
    unfold Mix.z
    constructor <;> linarith [(u i).buy.qn,(u i).sell.qn,(L i).2.2.2.2,(R i).2.2.2.2]
  · intro i
    apply abs_le.mpr
    unfold Mix.x
    constructor <;> linarith only [abs_le.mp (L i).2.2.1,abs_le.mp (R i).2.2.1]
  · intro i
    apply abs_le.mpr
    unfold Mix.z
    constructor <;> linarith only [abs_le.mp (L i).2.2.2.1,abs_le.mp (R i).2.2.2.1]


theorem rounding (hn : 0 < n) :
    grid_threshold n hn ≤ Net.sample n hn + 2*(1/(n:ℝ))^2 := by
  let p := equal n hn
  have ht : 0 ≤ Net.sample n hn := Net.table_nn _ _ _
  have h0 : 0 ≤ Net.sample n hn + 2*(1/(n:ℝ))^2 := add_nonneg ht (by positivity)
  apply (grid_cutoff hn _).1
  refine ⟨h0,grid_normal hn h0 ?_⟩
  intro w hw k hk
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hδ : 1/(n:ℝ)^3 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by exact_mod_cast hn))
  have hh : 0 ≤ 1/(n:ℝ) := by positivity
  obtain ⟨c,hc,_,_,hA,hB,hJ⟩ := accurate_book hn hw (resolution hn) (by positivity) hδ
  let u := book c hc
  have hu := p.price_bound u (price_le_table hn c hc) k hk
  have ha := normal_scale hn hw k
  have he : p.J u - p.J w ≤ 8 * (1/(n:ℝ)) * (1/(n:ℝ)^3) := by
    rw [normal_B hn hw] at hJ
    have hf : 1/(n:ℝ)^3 ≤ 1/(n:ℝ) :=
      one_div_le_one_div_of_le hp (le_self_pow₀ (by exact_mod_cast hn) (by decide : 3 ≠ 0))
    rw [show (2:ℝ)/n = 2*(1/n) by ring] at hJ
    linarith only [hJ,mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ 1/(n:ℝ)^3),
      mul_nonneg hh (by positivity : 0 ≤ 1/(n:ℝ)^3)]
  unfold u p at hu he
  unfold Net.sample at *
  linarith only [hu,mul_le_mul_of_nonneg_left ha hh,mul_le_mul_of_nonneg_left he hk,
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg k)) hB) ht]

theorem both_rounding (hn : 0 < n) :
    0 ≤ grid_threshold n hn - Net.sample n hn ∧
    grid_threshold n hn - Net.sample n hn ≤ 2 / (n:ℝ)^2 := by
  refine ⟨sub_nonneg.mpr (Floor.code_le hn _),?_⟩
  have h := rounding hn
  rw [div_pow,one_pow,←mul_div_assoc,mul_one] at h
  linarith only [h]

end Impact.Weave
