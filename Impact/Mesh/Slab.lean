import Impact.Mesh.Slot
/-! Coarsening of the cell averages of an optimal schedule. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Mesh
open Relax Strict Phase Choice
variable {x z : ℝ → ℝ} {n : ℕ} {a h : ℝ} {i j : ℤ}

def tile (hh : 0 < h) (a : ℝ) (i : ℤ) : Cell :=
  ⟨node h a i,node h a (i+1),by rw [node_add];linarith⟩

theorem tile_len (hh : 0 < h) (a : ℝ) (i : ℤ) : (tile hh a i).len = h := by
  simp only [Cell.len,tile,node_add,add_sub_cancel_left]

theorem node_mono (hh : 0 < h) (a : ℝ) (hij : i ≤ j) : node h a i ≤ node h a j := by
  unfold node
  gcongr

theorem node_lo (hh : 0 < h) (hl : a ≤ h) (hi : 1 ≤ i) : 0 ≤ node h a i := by
  have he := node_mono hh a hi
  simpa [node] using (show 0 ≤ node h a i from le_trans (by simpa [node] using hl) he)

theorem node_hi (hn : Step n h) (ha : 0 ≤ a) (hi : i ≤ n) : node h a i ≤ 1 := by
  apply (node_mono hn.pos a hi).trans
  rw [node,Int.cast_natCast,hn.eq]
  linarith

theorem Profile.track (p : Profile x z) (hn : Step n h) (ha : 0 ≤ a) (hb : a ≤ h) :
    Track n h (sample x h a) (sample z h a) := by
  refine ⟨hn,sample_packed _ hn ha hb,sample_packed _ hn ha hb,
    sample_bound p.left hn.pos _,sample_bound p.right hn.pos _,?_⟩
  intro i j hi hj he
  have hlo := node_lo hn.pos hb hi
  have hhi := node_hi hn ha (show i ≤ (n:ℤ) by omega)
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hh := hn.pos
  have hd : 0 ≤ (j:ℝ)*h := mul_nonneg (by linarith) hh.le
  obtain ⟨y,q,g⟩ := p.window (node h a i) ⟨hlo,hhi⟩ (3*(j*h))
  have get (l : ℤ) (hl : i ≤ l) (hu : l ≤ i+2*j) :
      Hull y q (3600*rad (3*(j*h))) (sample x h a l) (sample z h a l) := by
    have hw := node_mono hh a hl
    have hv := node_hi hn ha (show l+1 ≤ (n:ℤ) by omega)
    have hc := node_mono hh a (show l ≤ l+1 by omega)
    have heq (f : ℝ → ℝ) (hf : Field 1200 f) :
        mean (tile hh a l) f = sample f h a l := by
      have h1 := sample_on hf (c:=tile hh a l)
        (stop_in (hlo.trans hw) (hc.trans hv)).symm
        (stop_in ((hlo.trans hw).trans hc) hv).symm hh
      rw [mean,h1,tile_len,mul_div_cancel_left₀ _ hh.ne']
    rw [←heq x p.left,←heq z p.right]
    apply g
    · intro t ht
      exact ⟨lt_of_le_of_lt (hlo.trans hw) ht.1,ht.2.trans hv⟩
    · intro t ht
      have h1 : node h a i ≤ t := hw.trans ht.1.le
      have h2 := (show t ≤ node h a (l+1) from ht.2).trans
        (node_mono hh a (show l+1 ≤ i+2*j+1 by omega))
      rw [abs_of_nonpos (sub_nonpos.mpr h1),abs_of_nonneg (mul_nonneg (by norm_num) hd)]
      unfold node at h2 ⊢
      push_cast at h2
      linarith only [h2,mul_le_mul_of_nonneg_right hj' hh.le]
  refine ⟨y,q,_,mul_nonneg (by norm_num) (rad_nn _),?_,get i le_rfl (by omega),
    get (i+j) (by omega) (by omega),get (i+2*j) (by omega) le_rfl⟩
  rw [rad_mul]
  have hc : rad 3 ≤ 3 := by
    rw [rad_eq (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (show (3/4:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  linarith only [mul_le_mul_of_nonneg_right hc (rad_nn (j*h))]

theorem Step.half (hn : Step n h) : Step (2*n) (h/2) := by
  refine ⟨by have := hn.nat;omega,half_pos hn.pos,?_⟩
  push_cast
  linarith only [hn.eq]

theorem Profile.join (p : Profile x z) (hn : Step n h) (ha : 0 ≤ a) (hb : a ≤ h/2) :
    project x z h a + project x z h (a+h/2) ≤
      2 * project x z (h/2) a + 16*scale*(rad h)^2 := by
  have ht := p.track hn.half ha hb
  have hg := pair_gain ht.xp ht.zp ht.step ht.lags
  have he (f : ℝ → ℝ) (k : ℤ) : pair (sample f (h/2) a) k = sample f h (a-k*(h/2)) := by
    rw [←sample_pair,mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))]
  rw [he,he,he,he,mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))] at hg
  simp only [Int.cast_zero,Int.cast_neg,Int.cast_one,zero_mul,sub_zero,neg_mul,one_mul,
    sub_neg_eq_add] at hg
  have hr : rad (h/2) ≤ rad h := rad_mono (by rw [abs_of_pos hn.pos,abs_of_pos hn.half.pos];linarith [hn.pos])
  exact hg.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rad_nn _) hr 2)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) scale_pos.le)))

end Impact.Mesh
