import Impact.Cone.Linear
import Impact.Gap.Result
/-! Cancellation of the two retained quadratic terms. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap Gap.Panels

variable {N : List Node} {L : List Site} {M : List Entry} {ι : Type} [Fintype ι]

theorem source_product (r : Grid ι) (m : ι → Mix) {Y : ℝ → ℝ} (hy : Continuous Y) :
    prodI (source r (fun i => cutInv*(m i).z)) (cent Y) =
      cutInv*Gap.B*fieldProduct r m Y := by
  let z := fun i => cutInv*(m i).z
  unfold prodI fieldProduct
  rw [←r.sum_mass _ (Strict.mul_on unit (inverse r z).ig (cent_cont hy)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Cell.mass_mul,←Cell.mass_mul]
  apply Cell.mass_congr
  intro t ht
  rw [source_eq r _ i ht]
  ring

theorem safe (r : Run N) (d : MatrixData N L M)
    (hr : ∀ x y, Cone.AllBad N L x y → False)
    (g : Grid ι) (m : ι → Mix) (hm : g.Balanced m) :
    0 ≤ g.J m + 2484/100000*g.D m := by
  let z := fun i => cutInv*(m i).z
  have hi := inverse g z
  obtain ⟨b,hb⟩ := center hi.cf
  let Y := signal g m b
  let Z := fun t => source g z t + b*ell t
  have ht : Weak Y Z := by simpa only [mul_one] using hi.add (weak_one.scale b)
  have he : prodI ell (cent Y) = 0 := hb
  have hy : prodI Z (cent Y) = cutInv*Gap.B*fieldProduct g m Y := by
    unfold Z
    rw [prodI_add hi.ig (ell_int.const_mul b) (cent_cont ht.cf),prodI_scale,he,mul_zero,add_zero]
    exact source_product _ _ ht.cf
  obtain ⟨x,s⟩ := Gap.signal profile.cp profile.pos ht.cf he
  have hu := r.build.estimate ht he
  rw [hy] at hu
  have hn : 0 ≤ fieldProduct g m Y :=
    nonneg_of_mul_nonneg_right (show 0 ≤ cutInv*Gap.B*fieldProduct g m Y by linarith only [hu])
      (mul_pos cutInv_pos B_pos)
  have hj : 70*(cutInv*Gap.B*fieldProduct g m Y) ≤ crossLoss*fieldProduct g m Y := by
    unfold crossLoss
    linarith only [mul_le_mul_of_nonneg_left B_le (mul_nonneg cutInv_pos.le hn)]
  suffices hh : 0 ≤ liability g m by
    norm_num [liability,cutInv,cutNum,cutDen] at hh
    linarith only [hh]
  by_contra! bad
  apply hr (unit.mass (projected N d.a x)) (unit.mass (projected N d.b x))
  intro f W cert rel
  obtain ⟨P,Q,a,hc,hv⟩ := cert
  obtain ⟨h₁,h₂⟩ := Cone.joined_sum r d a rel s.cx
  rw [←h₁,←h₂]
  have hk := a.energy r s ht
  rw [hy] at hk
  refine ⟨_,Fields.ledger g m hm (a.fields r s) hc hv he bad.le,?_⟩
  unfold account
  change liability g m-crossLoss*fieldProduct g m Y+_ < _
  linarith only [hk,hj,bad]

theorem by_mesh (c : ℝ) (hc : 0 < c) (h : ∀ n : ℕ, ∀ m : Fin (n+1) → Mix,
    (equal (n+1) n.succ_pos).Balanced m →
    0 ≤ (equal (n+1) n.succ_pos).J m+c*(equal (n+1) n.succ_pos).D m) :
    threshold ≤ c := by
  have ht : Tendsto (fun n => c + F (2*step n)) atTop (𝓝 (c)) := by
    simpa only [add_zero] using F_lim.const_add (c)
  apply ge_of_tendsto' ht
  intro n
  have hs := (equal (n+1) n.succ_pos).upper (equal_mesh _) (by positivity) (h n)
  rw [Nat.cast_add,Nat.cast_one] at hs
  exact threshold_le hs

end Impact.Rank

