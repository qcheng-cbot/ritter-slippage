import Impact.Mesh.Sequence
/-! Pairing two neighboring averages, with either parity. -/
noncomputable section
namespace Impact.Mesh
variable {x z : ℤ → ℝ} {j k : ℤ} {h : ℝ}

def pair (x : ℤ → ℝ) (k i : ℤ) := (x (2*i+k) + x (2*i+k+1))/2

theorem Short.pair (hx : Short x) (k : ℤ) : Short (Mesh.pair x k) := by
  convert ((hx.dbl k).add (hx.dbl (k+1))).mul (fun _ => 1/2) using 1
  ext i
  simp only [Mesh.pair,add_assoc]
  ring

def quad (x z : ℤ → ℝ) (j i : ℤ) := (x (i+2*j) + x (i+2*j+1)) * (z i + z (i+1))

theorem quad_short (hz : Short z) (x : ℤ → ℝ) (j : ℤ) : Short (quad x z j) :=
  (hz.add (hz.shift 1)).left _

theorem corr_quad (h : ℝ) (x z : ℤ → ℝ) (j k : ℤ) :
    corr (2*h) (pair x k) (pair z k) j = h/2 * ∑' i, quad x z j (2*i+k) := by
  rw [corr]
  have he (i : ℤ) : pair x k (i+j)*pair z k i = (1/4)*quad x z j (2*i+k) := by
    rw [pair,pair,quad,show 2*(i+j)+k=2*i+k+2*j by ring]
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  ring

theorem corr_shift (h : ℝ) (x z : ℤ → ℝ) (j k : ℤ) :
    h*(∑' i, x (i+j)*z (i+k)) = corr h x z (j-k) := by
  rw [corr,← trans_sum (fun i => x (i+(j-k))*z i) k]
  congr 1
  apply tsum_congr
  intro i
  rw [show i+k+(j-k)=i+j by ring]

theorem quad_corr (hz : Short z) (x : ℤ → ℝ) (j : ℤ) (h : ℝ) :
    h*(∑' i, quad x z j i) = 2*corr h x z (2*j)+corr h x z (2*j-1)+corr h x z (2*j+1) := by
  have ha : Summable (fun i => x (i+2*j)*z i) := (hz.left _).sum
  have hb : Summable (fun i => x (i+2*j)*z (i+1)) := ((hz.shift 1).left _).sum
  have hc : Summable (fun i => x (i+(2*j+1))*z i) := (hz.left _).sum
  have hd : Summable (fun i => x (i+(2*j+1))*z (i+1)) := ((hz.shift 1).left _).sum
  simp only [quad,add_mul,mul_add,add_assoc _ (2*j)]
  rw [(ha.add hc).tsum_add (hb.add hd),ha.tsum_add hc,hb.tsum_add hd,
    mul_add,mul_add,mul_add,corr_shift,corr_shift,add_sub_cancel_right]
  unfold corr
  ring

theorem merged (hz : Short z) (x : ℤ → ℝ) (j : ℤ) (h : ℝ) :
    corr (2*h) (pair x 0) (pair z 0) j +
    corr (2*h) (pair x (-1)) (pair z (-1)) j =
    (2*corr h x z (2*j)+corr h x z (2*j-1)+corr h x z (2*j+1))/2 := by
  rw [corr_quad,corr_quad,←mul_add,←quad_corr hz]
  have hd := split_left (quad_short hz x j)
  simp only [add_zero,← sub_eq_add_neg]
  rw [←hd]
  ring

end Impact.Mesh
