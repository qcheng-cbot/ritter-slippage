import Impact.Mesh.Slab
/-! Moving a grid transfers just a small amount across each boundary.
The signed transfers form a first difference. -/
noncomputable section
namespace Impact.Mesh
open Relax Phase
variable {x z : ℤ → ℝ} {n : ℕ} {h a U V : ℝ} {f : ℝ → ℝ}

def flux (f : ℝ → ℝ) (h a : ℝ) (i : ℤ) :=
  (flow f (node h 0 i) - flow f (node h a i))/h

theorem sample_flux (f : ℝ → ℝ) (h a : ℝ) (i : ℤ) :
    sample f h a i = sample f h 0 i + flux f h a i - flux f h a (i+1) := by
  unfold sample flux
  ring

theorem flux_bound (hf : Field 1200 f) (hh : 0 < h) (ha : 0 ≤ a) (i : ℤ) :
    |flux f h a i| ≤ 1200*(a/h) := by
  have hl := flow_lip hf (show node h a i ≤ node h 0 i by unfold node;linarith)
  rw [show node h 0 i - node h a i = a by unfold node;ring] at hl
  rw [flux,abs_div,abs_of_pos hh,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl hh.le

theorem flux_packed (f : ℝ → ℝ) (hn : Step n h) (ha : 0 ≤ a) (hb : a ≤ h) :
    Packed n (flux f h a) := by
  intro i hi
  rw [flux,flow,flow,stop,stop]
  have hh := hn.pos
  have huv : node h a i ≤ node h 0 i := by unfold node;linarith
  rcases hi with hi|hi
  · have hl : (i:ℝ) ≤ 0 := by exact_mod_cast hi.le
    have hz : node h 0 i ≤ 0 := by unfold node;linarith only [mul_nonpos_of_nonpos_of_nonneg hl hh.le]
    rw [max_eq_left ((min_le_right _ _).trans hz),
      max_eq_left ((min_le_right _ _).trans (huv.trans hz)),sub_self,zero_div]
  · have hl : (n:ℝ)+1 ≤ i := by exact_mod_cast (show (n:ℤ)+1 ≤ i by omega)
    have hz : 1 ≤ node h a i := by
      unfold node
      linarith only [mul_le_mul_of_nonneg_right hl hh.le,hb,hn.eq]
    rw [min_eq_left (hz.trans huv),min_eq_left hz,sub_self,zero_div]

theorem corr_box (hn : Step n h) (hz : Packed n z)
    (hx : ∀ i, |x i| ≤ U) (hb : ∀ i, |z i| ≤ V) (j : ℤ) :
    |corr h x z j| ≤ 2*U*V := by
  have he : ∀ i ∉ Finset.Icc 0 (n:ℤ), x (i+j)*z i = 0 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [hz i (by omega),mul_zero]
  have hp := (abs_nonneg _).trans (hx 0)
  have hq := (abs_nonneg _).trans (hb 0)
  rw [corr,tsum_eq_sum he,abs_mul,abs_of_pos hn.pos]
  have hc : ∑ i ∈ Finset.Icc 0 (n:ℤ), |x (i+j)*z i| ≤
      ∑ _ ∈ Finset.Icc 0 (n:ℤ), U*V := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul (hx _) (hb _) (abs_nonneg _) hp
  apply (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hc) hn.pos.le).trans
  simp only [Finset.sum_const,nsmul_eq_mul,Int.card_Icc,sub_zero]
  rw [show ((n:ℤ)+1).toNat = n+1 by omega]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hn.le (mul_nonneg hp hq),
    congrArg (fun u => u*(U*V)) hn.eq]

theorem corr_split (hu : Short x) (hv : Short z) {y w : ℤ → ℝ}
    (hw : Short w) (j : ℤ) (h : ℝ) :
    corr h (fun i => y i+x i-x (i+1)) (fun i => w i+z i-z (i+1)) j =
    corr h y w j +
      (corr h x (fun i => w i+z i-z (i+1)) j -
        corr h x (fun i => w i+z i-z (i+1)) (j+1)) +
      (corr h y z j - corr h y z (j-1)) := by
  let f i := w i+z i-z (i+1)
  have e (i : ℤ) :
      (y (i+j)+x (i+j)-x (i+j+1))*f i =
        y (i+j)*w i + (x (i+j)*f i-x (i+(j+1))*f i) +
        (y (i+j)*z i-y (i+j)*z (i+1)) := by
    unfold f
    rw [add_assoc]
    ring
  have ha : Summable (fun i => y (i+j)*w i) := (hw.left _).sum
  have hb : Summable (fun i => x (i+j)*f i) := ((hu.shift j).mul _).sum
  have hc : Summable (fun i => x (i+(j+1))*f i) := ((hu.shift (j+1)).mul _).sum
  have hd : Summable (fun i => y (i+j)*z i) := (hv.left _).sum
  have he : Summable (fun i => y (i+j)*z (i+1)) := ((hv.shift 1).left _).sum
  change corr h (fun i => y i+x i-x (i+1)) f j = _
  rw [corr]
  simp_rw [e]
  rw [(ha.add (hb.sub hc)).tsum_add (hd.sub he),ha.tsum_add (hb.sub hc),hb.tsum_sub hc,
    hd.tsum_sub he,mul_add,mul_add,mul_sub,mul_sub,corr_shift]
  rfl

end Impact.Mesh
