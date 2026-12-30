import Impact.Choice.Contact
/-! Both signs are simple branches when the backward field is nonzero.
These estimates require no regularity assumption on the control. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

variable {a b r s y q u v m M d h : ℝ}

theorem Wins.reverse (hr : Wins y q r) : Wins (-y) (-q) (-r) := by
  intro w
  have he := hr (-w)
  simp only [H,abs_neg] at he ⊢
  linarith only [he]

theorem Wins.swap (hr : Wins y q r) (hs : Wins u v s) :
    (billRate s - billRate r)*(u-y)+(s-r)*(v-q) ≤ 0 := by
  have ha := hr s;have hb := hs r
  unfold H at ha hb
  unfold billRate
  linarith only [ha,hb]

def slopeCeiling (M : ℝ) := 2*M+threshold*(4*M^2+2)

theorem slope_pos (hm : 0 < M) : 0 < slopeCeiling M := by
  have h := Ritter.strict_pos
  unfold slopeCeiling;positivity

theorem Wins.away (hr : Wins y q r) (hm : 0 < M) (hb : |r| ≤ M)
    (hy : |y| ≤ M) (hq : d ≤ |q|) :
    d / slopeCeiling M ≤ |r| := by
  have hp := Ritter.strict_pos
  rw [div_le_iff₀ (slope_pos hm)]
  have he : q = -(2 * |r| * y + threshold*(4*r^3+2*r)) := by linarith only [hr.cubic]
  rw [he,abs_neg] at hq
  refine hq.trans ((abs_add_le _ _).trans ?_)
  have h1 : |2 * |r| * y| ≤ 2 * |r| * M := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*|r|)]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have h2 : |threshold*(4*r^3+2*r)| ≤ threshold * (4 * |r|^3+2 * |r|) := by
    rw [abs_mul,abs_of_pos hp]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : 0 < (4:ℝ)),
      abs_of_pos (by norm_num : 0 < (2:ℝ))]
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hb 2)
    (show 0 ≤ 4*threshold*|r| by positivity)
  unfold slopeCeiling
  linarith only [h1,h2,h3]

theorem Wins.curve (hr : Wins y q r) (hp : 0 < r) :
    0 ≤ 3*threshold*r^2 + threshold + y := by
  have hh := hr 0
  have he := hr.cubic
  rw [abs_of_pos hp] at he
  simp only [H,abs_of_pos hp,zero_mul] at hh
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hp)
  linarith only [hh,congrArg (fun x => x*r) he]

theorem Wins.compare (hr : Wins y q r) (hs : Wins u v s)
    (hm : 0 < m) (hmr : m ≤ r) (hrs : r ≤ s) (hsM : s ≤ M)
    (hy : |y-u| ≤ h) (hq : |q-v| ≤ h) :
    (s-r)*(6*threshold*m^2) ≤ (2*M+1)*h := by
  have hp := Ritter.strict_pos
  have hb := hm.trans_le hmr
  have hc := hb.trans_le hrs
  have he := hr.cubic
  have hf := hs.cubic
  rw [abs_of_pos hb] at he
  rw [abs_of_pos hc] at hf
  have hd : 6*threshold*m^2 ≤ 4*threshold*(s^2+s*r+r^2)+2*(threshold+y) := by
    linarith only [hr.curve hb, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hmr 2) hp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hrs 2) hp.le,
      mul_le_mul_of_nonneg_left hrs (mul_pos hp hb).le]
  have hi := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hrs)
  have hj := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hc.le
  have hk := mul_le_mul_of_nonneg_right hsM ((abs_nonneg _).trans hy)
  linarith only [hi,hj,hk,he,hf,(abs_le.mp hq).2]

theorem Wins.same (hr : Wins y q r) (hs : Wins u v s)
    (hm : 0 < m) (hrm : m ≤ |r|) (hsm : m ≤ |s|) (hrM : |r| ≤ M)
    (hsM : |s| ≤ M) (he : 0 < r ↔ 0 < s)
    (hy : |y-u| ≤ h) (hq : |q-v| ≤ h) :
    |s-r| ≤ (2*M+1)*h/(6*threshold*m^2) := by
  have hp := Ritter.strict_pos
  rw [le_div_iff₀ (by positivity)]
  have hy' : |u-y| ≤ h := (abs_sub_comm _ _).trans_le hy
  have hq' : |v-q| ≤ h := (abs_sub_comm _ _).trans_le hq
  by_cases h1 : 0 < r
  · have h2 := he.mp h1
    rw [abs_of_pos h1] at hrm hrM
    rw [abs_of_pos h2] at hsm hsM
    rcases le_total r s with h3|h3
    · rw [abs_of_nonneg (sub_nonneg.mpr h3)]
      exact hr.compare hs hm hrm h3 hsM hy hq
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h3)]
      exact hs.compare hr hm hsm h3 hrM hy' hq'
  · have h2 := le_of_not_gt (mt he.mpr h1)
    rw [abs_of_nonpos (le_of_not_gt h1)] at hrm hrM
    rw [abs_of_nonpos h2] at hsm hsM
    rcases le_total r s with h3|h3
    · rw [abs_of_nonneg (sub_nonneg.mpr h3),show s-r= -r- -s by ring]
      exact hs.reverse.compare hr.reverse hm hsm (neg_le_neg h3) hrM
        (by rwa [neg_sub_neg]) (by rwa [neg_sub_neg])
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h3),show r-s= -s- -r by ring]
      exact hr.reverse.compare hs.reverse hm hrm (neg_le_neg h3) hsM
        (by rwa [neg_sub_neg]) (by rwa [neg_sub_neg])

end Impact.Choice
