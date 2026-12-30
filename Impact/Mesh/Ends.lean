import Impact.Mesh.Record
/-! Exact agreement with the equal grid at offset zero and localization
of the boundary error at every strictly interior offset. -/
noncomputable section
namespace Impact.Mesh
open Relax Phase
variable {m : ℝ → Mix} {x z : ℝ → ℝ} {h a : ℝ} {n : ℕ}

theorem Step.width (hn : Step n h) : 1/(n:ℝ) = h := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn.nat
  rw [div_eq_iff hp.ne',mul_comm]
  exact hn.eq.symm

theorem first_grid (hn : Step n h) (i : Fin n) :
    (equal n hn.nat).cell i = tile hn.pos 0 i := by
  simp only [equal,Tiles.uniform,Tiles.chain,unit_len,hn.width,tile,node,Int.cast_add,
    Int.cast_one,Int.cast_natCast,Nat.cast_add,Nat.cast_one,sub_zero]
  simp [unit]

theorem tight (hn : Step n h) (x : ℝ → ℝ) : OnGrid n (sample x h 0) := by
  intro i hi
  rcases hi with hi|hi
  · exact sample_packed _ hn le_rfl hn.pos.le _ (Or.inl hi)
  have he : 1 ≤ node h 0 i := by
    rw [node,sub_zero]
    exact hn.eq.symm.trans_le (mul_le_mul_of_nonneg_right
      (show (n:ℝ) ≤ i by exact_mod_cast hi) hn.pos.le)
  rw [sample,node_add,flow,flow,stop,stop,min_eq_left (le_add_of_le_of_nonneg he hn.pos.le),
    min_eq_left he,sub_self,zero_div]

theorem first_sample (hn : Step n h) (hx : Field 1200 x) :
    (fun i : Fin n => sample x h 0 i) = read (equal n hn.nat) x := by
  funext i
  have he : 0 ≤ node h 0 i := by rw [node,sub_zero];exact mul_nonneg (by positivity) hn.pos.le
  have hl := node_hi hn (le_refl 0) (show (i:ℤ)+1 ≤ n by omega)
  have hw := node_mono hn.pos 0 (show (i:ℤ) ≤ (i:ℤ)+1 by omega)
  have hg := sample_on hx (c:=tile hn.pos 0 i) (stop_in he (hw.trans hl)).symm
    (stop_in (he.trans hw) hl).symm hn.pos
  rw [read,first_grid hn,mean,hg,tile_len,mul_div_cancel_left₀ _ hn.pos.ne']

theorem Profile.exact (hp : Profile x z) (hn : Step n h) :
    project x z h 0 = record (equal n hn.nat) x z := by
  rw [project,identify _ _ _ (first_grid hn) (tight hn _) (tight hn _),
    first_sample hn hp.left,first_sample hn hp.right]
  rfl

theorem wide_packed (x : ℝ → ℝ) (hn : Step n h) (ha : 0 ≤ a) (hb : a ≤ h) :
    OnGrid (n+1) (sample x h a) :=
  fun i hi => sample_packed _ hn ha hb i (by omega)

theorem conserve (hx : Field 1200 x) (hn : Step n h) (ha : 0 < a) (hb : a < h) :
    Same (wide hn a) (fun i => sample x h a i) (trim hn ha hb) (read (trim hn ha hb) x) := by
  refine ⟨fun i => sample_bound hx hn.pos a i,read_bound _ hx,fun i => ?_⟩
  dsimp only
  rw [read_mass,wide_eq,tile_len]
  exact (sample_on hx (cut_lo hn ha hb i) (cut_hi hn ha hb i) hn.pos).symm

theorem Best.edge (hm : Best m) (hn : Step n h) (ha : 0 < a) (hb : a < h) :
    I m - project (X m) (Z m) h a ≤ scale * (rad h)^2 := by
  let p := trim hn ha hb
  have hg := (shrink hn ha hb).mat (conserve hm.profile.left hn ha hb)
    (conserve hm.profile.right hn ha hb) hn.pos
  rw [←identify _ _ _ (wide_eq hn a) (wide_packed (X m) hn ha.le hb.le)
    (wide_packed (Z m) hn ha.le hb.le)] at hg
  change |project (X m) (Z m) h a-record p (X m) (Z m)| ≤ _ at hg
  unfold scale
  linarith only [(abs_le.mp hg).1,hm.below p,
    mul_le_mul_of_nonneg_right (rad_small hn.pos.le hn.le) (rad_nn h),sq_nonneg (rad h)]

end Impact.Mesh
