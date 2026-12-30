import Impact.Floor.First
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix}

def Y (h g L : ℝ) (w : Fin n → Mix) (i : Fin n) := g*lead h (readZ w) i + L
def Q (h g : ℝ) (w : Fin n → Mix) (i : Fin n) := g*lag h (readX w) i

structure Station (h s g L : ℝ) (w : Fin n → Mix) : Prop where
  step : Step n h
  champ : Champion (equal n step.nat) s w
  lo : 1 ≤ g
  hi : g ≤ 50
  min : ∀ i, Minimum (Y h g L w i) (Q h g w i) (w i)

theorem cost_fields (hn : Step n h) (hg : g*s=threshold) (L : ℝ)
    (w v : Fin n → Mix) :
    (∑ i, h * price (Y h g L w i) (Q h g w i) (v i)) =
      g*drift (equal n hn.nat) s w v + L*net (equal n hn.nat) v := by
  rw [drift,pairCost,pairCost,front hn (readX v),back hn]
  simp only [Tiles.D,net,len hn,mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold price Y Q readX readZ
  rw [←hg]
  ring

theorem stationary (hn : Step n h) (he : s=Ritter.grid_threshold n hn.nat) (hs : 1/50 < s) :
    ∃ g L, ∃ w : Fin n → Mix, Station h s g L w := by
  obtain ⟨w,hw⟩ := winner hn he hs
  obtain ⟨l,hl⟩ := hw.multiplier
  have h0 : 0 < s := hw.fee
  let g := threshold/s
  have hg : g*s=threshold := div_mul_cancel₀ _ h0.ne'
  have h1 : 1 ≤ g := (one_le_div h0).2 (he.trans_le
    ((Ritter.grid_cutoff _ _).1 (Ritter.grid_threshold_safe _)))
  have h2 : g ≤ 50 := (div_le_iff₀ h0).2 (by linarith only [hs,threshold_basic])
  let L := g*l
  let p := equal n hn.nat
  let f (i : Fin n) (v : Mix) := price (Y h g L w i) (Q h g w i) v
  have ha (v : Fin n → Mix) :
      (∑ i, h*f i (w i)) ≤ ∑ i, h*f i (v i) := by
    unfold f
    rw [cost_fields hn hg,cost_fields hn hg,show net p w=0 from hw.bal,mul_zero,add_zero]
    unfold L
    rw [mul_assoc g l,←mul_add]
    exact mul_le_mul_of_nonneg_left (hl v) (by linarith only [h1])
  refine ⟨g,L,w,hn,hw,h1,h2,?_⟩
  intro i r
  rw [←single_H]
  change f i (w i) ≤ f i (single r)
  by_contra! e
  let v : Fin n → Mix := Function.update w i (single r)
  apply (ha v).not_gt
  have ht : h * f i (v i) < h*f i (w i) := by
    simpa only [v,Function.update_self] using mul_lt_mul_of_pos_left e hn.pos
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,ht⟩
  by_cases hj : j=i
  · subst j;exact ht.le
  · exact le_of_eq (by simp only [v,Function.update_of_ne hj])

theorem Station.gp (hw : Station h s g L w) : 0 < g := by linarith only [hw.lo]

theorem Station.before (hw : Station h s g L w) (i : Fin n) :
    |lead h (readZ w) i| ≤ 3 := by
  nlinarith only [before_sq hw.step w i,hw.champ.cap,sq_abs (lead h (readZ w) i)]

theorem Station.after (hw : Station h s g L w) (i : Fin n) :
    |lag h (readX w) i| ≤ 3 := by
  nlinarith only [after_sq hw.step w i,hw.champ.cap,hw.champ.norm,sq_abs (lag h (readX w) i)]

theorem Station.yb (hw : Station h s g L w) (i : Fin n) :
    |Y h g L w i-L| ≤ 150 := by
  rw [Y,add_sub_cancel_right,abs_mul,abs_of_pos hw.gp]
  exact (mul_le_mul hw.hi (hw.before i) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem Station.qb (hw : Station h s g L w) (i : Fin n) :
    |Q h g w i| ≤ 150 := by
  rw [Q,abs_mul,abs_of_pos hw.gp]
  exact (mul_le_mul hw.hi (hw.after i) (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Impact.Floor
