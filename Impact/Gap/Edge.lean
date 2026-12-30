import Impact.Gap.Assemble
/-! Affine minorants of the singular interaction.
Each ordered pair of segments has its own tangent parameter. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

set_option maxHeartbeats 1200000

def pre (r : ℕ) := (7588695:ℝ)/(1600000*((r:ℝ)/T)^11)
def rate (r : ℕ) (h t u : ℝ) := pre r * (11*time r - 7*(h+(t-u)))

theorem tangent_pow {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    11*a^4*x^7 ≤ 4*a^11 + 7*x^11 := by
  rw [←sub_nonneg]
  rcases le_total a x with h|h
  · obtain ⟨z,hz,e⟩ := exists_nonneg_add_of_le h
    rw [←e]
    ring_nf
    positivity
  · obtain ⟨z,hz,e⟩ := exists_nonneg_add_of_le h
    rw [←e]
    ring_nf
    positivity

theorem pre_pos {r : ℕ} (hr : 0 < r) : 0 < pre r := by
  have := Tpos
  unfold pre
  positivity

theorem tangent_rate {r : ℕ} {h t u : ℝ} (hr : 0 < r) (hh : 0 < h) (hu : u ≤ t) :
    rate r h t u ≤ wt h (t-u) * d := by
  let x := h+(t-u)
  let a := (r:ℝ)/T
  have ht := Tpos
  have hx : 0 < x := add_pos_of_pos_of_nonneg hh (sub_nonneg.mpr hu)
  have ha : 0 < a := by unfold a;positivity
  have hy : 0 < fourth x := Real.rpow_pos_of_pos hx _
  have he : x^(-7/4:ℝ) = 1/(fourth x)^7 := by
    rw [fourth,←Real.rpow_mul_natCast hx.le,one_div,←Real.rpow_neg hx.le]
    congr 1;norm_num
  have hm := tangent_pow ha.le hy.le
  rw [wt_eq (sub_nonneg.mpr hu),rate,pre,time,d]
  change 7588695/(1600000*a^11)*(11*a^4-7*x) ≤ 3/4 * x^(-7/4:ℝ)*(2529565/100000)
  rw [he]
  field_simp
  have hf : fourth x^11 = x*fourth x^7 := by
    rw [show (11:ℕ) = 4+7 by decide,pow_add,root4 hx.le]
  rw [hf] at hm
  linarith only [hm]

def weight (u v : Node) := (link u v:ℝ)/J
def Test (r : ℕ) (h : ℝ) (u v : Node) :=
  weight u v ≤ u.base * v.gain * rate r h u.tick v.mean

theorem corner_limit {r : ℕ} {u v : Node} (hr : 0 < r)
    (hc : 1600000*link u v*r^11 + 7588695*u.z^3*v.a*S*(7*u.z^4) <
      7588695*u.z^3*v.a*S*(11*r^4+7*v.y)) :
    weight u v < u.base * v.gain * rate r 0 u.tick v.mean := by
  have he : 1600000*(link u v:ℝ)*r^11 + 7588695*(u.z:ℝ)^3*v.a*S*(7*(u.z:ℝ)^4) <
      7588695*(u.z:ℝ)^3*v.a*S*(11*(r:ℝ)^4+7*(v.y:ℝ)) := by exact_mod_cast hc
  have ht := Tpos
  have hj := Jpos
  unfold weight Node.base Node.gain rate pre Node.tick time Node.mean S
  unfold S at he
  push_cast at he ⊢
  field_simp
  linarith only [he]

theorem corner_sound {r : ℕ} {u v : Node} (hr : 0 < r)
    (hc : corner r u v = true) : ∀ᶠ n in atTop, Test r (step n) u v := by
  simp only [corner,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  rcases hc with ⟨h1,h2⟩|h
  · exact Eventually.of_forall fun _ => by simp [Test,weight,Node.gain,h1,h2]
  have he := corner_limit hr h
  have hh : Tendsto (fun n => u.base*v.gain*rate r (step n) u.tick v.mean)
      atTop (𝓝 (u.base*v.gain*rate r 0 u.tick v.mean)) :=
    ((show Continuous (fun y => u.base*v.gain*rate r y u.tick v.mean) by
      unfold rate;fun_prop).continuousAt.tendsto.comp step_lim)
  exact (hh.eventually (lt_mem_nhds he)).mono (fun _ hn => le_of_lt hn)

theorem supported {p : ℝ → ℝ} {t u h a z : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hh : 0 < h) (hpt : 0 < p t) (hp : 0 < p u)
    (hw : z ≤ pow34 t*a*(wt h (t-u)*d)) (hm : a*amp u*p u^2 ≤ pow34 u) :
    z*(rho p t*rho p u) ≤ wt h (t-u)*(d*q p t*leftP p u) := by
  have h0 := mul_le_mul_of_nonneg_right hw
    (mul_nonneg (mul_nonneg (ell_nn ht.le) (ell_nn hu.le)) (mul_nonneg (mul_nonneg (amp_nn t) (pow_nonneg hpt.le 5)) (pow_nonneg hp.le 3)))
  have hn := mul_le_mul_of_nonneg_right hm
    (mul_nonneg (mul_nonneg (mul_nonneg (wt_nn hh (t-u)) (show 0 ≤ d by unfold d;norm_num))
      (ell_nn hu.le)) (mul_nonneg (amp_nn t) (pow_nonneg hpt.le 5)))
  have h1 : z * (ell t*ell u*amp t*(p t)^5*p u^3) ≤ wt h (t-u)*d*ell u*amp t*p t^5*a*p u^3 := by
    linarith only [h0,congrArg (fun r => wt h (t-u)*d*a*ell u*amp t*p t^5*p u^3*r) (pow34_mul ht)]
  unfold rho q leftP
  linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg (amp_nn u) (pow_nonneg hp.le 2)),
    mul_le_mul_of_nonneg_right hn (pow_nonneg hp.le 3),
    congrArg (fun r => wt h (t-u)*d*amp t*p t^5*p u^3*r) (pow34_mul hu)]

end Panels
end Impact.Gap
