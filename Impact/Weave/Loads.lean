import Impact.Weave.Haar
/-! Bound the integrated size of each Haar layer by the mixed quadratic and cubic differences. -/
noncomputable section
namespace Impact.Weave
open Mesh Phase Relax Finset
variable {m : ℝ → Mix} {n : ℕ} {h y a b T : ℝ} {x z : ℤ → ℝ}

def root4 (h : ℝ) := h / rad h

theorem root_pos (hh : 0 < h) : 0 < root4 h := div_pos hh (rad_pos hh)

theorem root_mass (hh : 0 < h) : root4 h * rad h = h :=
  div_mul_cancel₀ _ (rad_pos hh).ne'

theorem root_cube (hh : 0 < h) : root4 h ^ 3 = rad h := by
  rw [root4,div_pow,div_eq_iff (pow_ne_zero _ (rad_pos hh).ne'),←pow_succ',rad_four hh.le]

theorem root_four (hh : 0 < h) : root4 h ^ 4 = h := by
  rw [pow_succ',root_cube hh,root_mass hh]

theorem young (hy : 0 ≤ y) (ha : 0 ≤ a) : y*a^2 ≤ a^3+y^3 := by
  rcases le_total y a with he|he
  · linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg a),pow_nonneg hy 3]
  · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha he 2) hy,pow_nonneg ha 3]

theorem point_load (hh : 0 < h) (ht : 0 ≤ T) (ha : |a| ≤ 2400) (b : ℝ) :
    (|a| * (3*rad h)+|b| * (3*rad h))*T^2 ≤
    6*h*T^3 + 7200*root4 h*(|a|^2+|b|^3) := by
  have hp := root_pos hh
  have hx := mul_le_mul_of_nonneg_left (young (abs_nonneg a) (mul_nonneg hp.le ht)) hp.le
  have hz := mul_le_mul_of_nonneg_left (young (abs_nonneg b) (mul_nonneg hp.le ht)) hp.le
  have ha' := mul_le_mul_of_nonneg_right ha (mul_nonneg hp.le (sq_nonneg |a|))
  have he := mul_nonneg hp.le (pow_nonneg (abs_nonneg b) 3)
  linarith only [hx,hz,ha',he,congrArg (fun t => t*T^3) (root_four hh),
    congrArg (fun t => t*((|a|+|b|)*T^2)) (root_cube hh)]

theorem evens_le (n : ℕ) (x z : ℤ → ℝ) :
    ∑ i ∈ range n, distPower x z (2*i) (2*i+1) ≤ volumePower (2*n) x z 1 := by
  let r := fun i : ℕ => (2*i:ℤ)
  have hin : Function.Injective r := by intro i j he;unfold r at he;omega
  have hs : (range n).image r ⊆ Icc (-(1:ℤ)) (2*n:ℕ) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj
    rw [mem_Icc]
    unfold r
    omega
  unfold volumePower
  have hu := sum_le_sum_of_subset_of_nonneg (f:=fun i => distPower x z i (i+1)) hs
    (fun i _ _ => by unfold distPower;positivity)
  rwa [sum_image hin.injOn] at hu

theorem load_nn (f : ℝ → ℝ) (n : ℕ) (h : ℝ) : 0 ≤ load f n h :=
  sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (rad_nn h)))

theorem load_bound (hm : Best m) (hn : Step (2*n) h) (ht : 0 ≤ T) :
    (load (X m) n h + load (Z m) n h)*T^2 ≤
      3*T^3 + 7200*root4 h*variation m (2*n) h := by
  let x := sample (X m) h 0
  let z := sample (Z m) h 0
  have hh := root_pos hn.pos
  have H := hm.profile.track hn (le_refl 0) hn.pos.le
  unfold load
  rw [←sum_add_distrib,sum_mul]
  calc
    _ ≤ ∑ i ∈ range n, (6*h*T^3 + 7200*root4 h*distPower x z (2*i) (2*i+1)) := by
      apply sum_le_sum
      intro i _
      have he : |jumpAt (X m) h i| ≤ 2400 := (H.box _ _).1
      have hg := point_load hn.pos ht he (jumpAt (Z m) h i)
      unfold distPower
      rw [abs_sub_comm (x _),abs_sub_comm (z _)]
      exact hg
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
      have he := hn.eq
      push_cast at he
      exact add_le_add (by linarith only [congrArg (fun v => v*T^3) he])
        (mul_le_mul_of_nonneg_left (evens_le n x z) (by positivity))

theorem loads (hm : Best m) {U : ℕ → ℝ} (hu : Rates m U) (hn : Step n h)
    (ht : 0 < T) (hsmall : 2*10^23*root4 (h/2)*U (2*n) ≤ T^3) :
    load (X m) n (h/2) + load (Z m) n (h/2) ≤ 4*T := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  have hp := root_pos hn.half.pos
  have hh := zero_le_one.trans (hu.large hn.half.nat)
  linarith only [hsmall,load_bound hm hn.half ht.le,
    mul_le_mul_of_nonneg_left (hu.variation hm hn) hp.le,mul_nonneg hp.le hh]

end Impact.Weave
