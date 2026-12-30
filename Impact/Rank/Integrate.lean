import Impact.Rank.Day

/-! Signed supporting inequalities, integrated against a time-sharing
strategy. The same price is charged when the trader is idle. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap

def Supports (Y P C f g money : ℝ → ℝ) (L M μ k : ℝ) :=
  ∀ t ∈ unit.dom, ∃ h d p : ℝ,
    P t = ell t * h*(eta (third (Y t))) ∧
    C t = ell t * d*(third (Y t))^8 ∧
    money t = ell t*p ∧
    ∀ u z : ℝ, M*h*eta u ≤ atom k (pow34 t) (amp t) d u z +
      pow34 t*(L*(z*|z|)-f t*z+g t*u^3/cutInv) + μ*amp t*u^5+p

variable {Y P C f g money : ℝ → ℝ} {L M j μ k : ℝ}

theorem unit_sign {c W d x y l h p u : ℝ} (hj : j = 1 ∨ j = -1)
    (hk : ∀ a z, M*h*eta a ≤ atom k W c d a z +
      W*(l*(z*|z|)-x*z+y*a^3/cutInv)+μ*c*a^5+p) (z : ℝ) :
    j*M*h*eta u ≤ atom k W c d u z + j*W*(l*(z*|z|)-x*z+y*u^3/cutInv)+j*μ*c*u^5+p := by
  rcases hj with rfl|rfl
  · linarith only [hk u z]
  have hh := hk (-u) (-z)
  unfold atom eta at *
  simp only [abs_neg] at hh
  linear_combination hh

theorem clear_time {t h d x y l p u : ℝ}
    (ht : t ∈ unit.dom)
    (hh : ∀ z, j*M*h*eta u ≤ atom k (pow34 t) (amp t) d u z +
      j*pow34 t*(l*(z*|z|)-x*z+y*u^3/cutInv)+j*μ*amp t*u^5+p) (z : ℝ) :
    j*M*(ell t*h*eta u) ≤
      k*(z^4+z^2+u^3*(z*|z|))-crossLoss*amp t*u^5*z +
      j*(l*(z*|z|)-x*z+y*u^3/cutInv)+ell t*d*u^8+j*μ*(ell t*(amp t*u^5))+ell t*p := by
  have ha := mul_le_mul_of_nonneg_right (hh z) (ell_nn ht.1.le)
  have he := pow34_mul (show 0 < t from ht.1)
  unfold atom at ha
  linear_combination ha +
    (k*(z^4+z^2+u^3*(z*|z|))-crossLoss*amp t*u^5*z +
      j*(l*(z*|z|)-x*z+y*u^3/cutInv))*he

set_option maxHeartbeats 1000000
theorem Supports.mix (hs : Supports Y P C f g money L M μ k) (hj : j = 1 ∨ j = -1)
    (m : Mix) (t : ℝ) (ht : t ∈ unit.dom) :
    j*M*P t ≤ tested Y f g L j k m t + C t + j*μ*(ell t*cent Y t) + money t := by
  obtain ⟨h,d,p,hp,hc,he,hh⟩ := hs t ht
  have one := clear_time ht (unit_sign (u:=third (Y t)) hj hh)
  have h1 := one m.buy.z
  have h2 := one (-m.sell.z)
  have h3 := one 0
  rw [abs_of_nonneg m.buy.zn,third_pow] at h1
  rw [abs_neg,abs_of_nonneg m.sell.zn,third_pow] at h2
  rw [abs_zero,third_pow] at h3
  rw [hp,hc,he]
  simp only [tested,Mix.cost,Mix.a,Mix.b,Mix.x,Mix.z,Side.e,Side.p,Side.q,cent,phi]
  linarith only [mul_le_mul_of_nonneg_left h1 m.buy.dn,mul_le_mul_of_nonneg_left h2 m.sell.dn,
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr m.space)]

theorem Supports.total {ι : Type} [Fintype ι] (r : Grid ι) (m : ι → Mix)
    (hm : r.Balanced m) {b : ℝ}
    (hs : Supports (signal r m b) P C f g money L M μ k) (ha : Adjoints f g)
    (hp : IntegrableOn P unit.dom) (hc : IntegrableOn C unit.dom)
    (hq : IntegrableOn money unit.dom) (hz : prodI ell (cent (signal r m b)) = 0)
    (hn : liability r m ≤ 0) (hk : 1 ≤ k) :
    M*|unit.mass P| ≤ account r m (signal r m b) C+unit.mass money := by
  obtain ⟨j,hj,he⟩ : ∃ j : ℝ, (j = 1 ∨ j = -1) ∧ |unit.mass P| = j*unit.mass P := by
    rcases le_total 0 (unit.mass P) with h|h
    · exact ⟨1,.inl rfl,by rw [abs_of_nonneg h,one_mul]⟩
    exact ⟨-1,.inr rfl,by rw [abs_of_nonpos h,neg_one_mul]⟩
  let e := fun t => ell t*cent (signal r m b) t
  have hf : IntegrableOn e unit.dom := Strict.mul_on unit ell_int (cent_cont (signal_cont r m b))
  have hh (i : ι) :
      j*M*(r.cell i).mass P ≤ (r.cell i).mass (tested (signal r m b) f g L j k (m i)) +
        (r.cell i).mass C + j*μ*(r.cell i).mass e + (r.cell i).mass money := by
    have h1 := (r.cell i).intg (tested_cont ha (signal_cont r m b) L j k (m i))
    have h2 := hc.mono_set (r.inside i)
    have h3 := (hf.mono_set (r.inside i)).const_mul (j*μ)
    have h4 := hq.mono_set (r.inside i)
    rw [←Cell.mass_mul,←Cell.mass_mul]
    unfold Cell.mass
    refine (setIntegral_mono_on ((hp.mono_set (r.inside i)).const_mul (j*M))
      (((h1.add h2).add h3).add h4) (r.cell i).meas
      fun t ht => hs.mix hj (m i) t (r.inside i ht)).trans_eq ?_
    exact (integral_add ((h1.add h2).add h3) h4).trans
      (congrArg (· + _) ((integral_add (h1.add h2) h3).trans
        (congrArg (· + _) (integral_add h1 h2))))
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,r.sum_mass _ hp,r.sum_mass _ hc,
    r.sum_mass _ hf,r.sum_mass _ hq,tested_total ha L j k r m hm b,show unit.mass e = 0 from hz] at hi
  rw [he,account]
  linarith only [hi,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk) hn]

end Impact.Rank
