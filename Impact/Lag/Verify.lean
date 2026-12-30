import Impact.Lag.Bound

noncomputable section
namespace Impact.Lag
open Cert

variable {b p q : ℕ} {s : Scale} {L : List Entry}

theorem valid (h : (account b s 0 L).good b s p q = true) :
    ∃ hn : L.length = s.T, (grid s L hn).Balanced (profile s L) ∧
      2/5 ≤ (grid s L hn).D (profile s L) ∧
      (grid s L hn).J (profile s L) + (p:ℝ)/q * (grid s L hn).D (profile s L) < 0 := by
  simp only [Report.good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn,hr⟩,hx⟩,hc⟩,hq⟩,hd⟩,hw⟩ := h
  change L.length = s.T at hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hT := s.Tpos
  have hR := s.Rpos
  have hM := s.Mpos
  have hH := s.Hpos
  refine ⟨hn,balanced s L hn hx,?_,?_⟩
  · have he : 2*((s.T:ℝ)*s.M*s.R^4) ≤ 5*(↑(mass (·.fee s) L):ℝ) := by
      exact_mod_cast hd
    rw [← budget s L hn] at he
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < s.T*(s.M:ℝ)*s.R^4 by positivity)
    linarith only [he]
  · let v := account b s 0 L
    have he : (q:ℝ)*s.T*s.R*v.agree b + p*(s.H:ℝ)*s.M*(mass (·.fee s) L:ℝ) <
        q*(s.T:ℝ)*s.R*v.cross b := by exact_mod_cast hw
    have hh := exposure b s L hn hr hc
    have hm := mul_le_mul_of_nonneg_left hh (mul_pos (mul_pos hq' hT) hR).le
    rw [← budget s L hn] at he
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s.T:ℝ)*s.R^4*s.H*s.M^2*q by positivity)
    rw [mul_zero,mul_add]
    have hs : (s.T:ℝ)*s.R^4*s.H*s.M^2*q * ((p:ℝ)/q * (grid s L hn).D (profile s L)) =
        p*(s.H:ℝ)*s.M * ((s.T:ℝ)*s.M*s.R^4 * (grid s L hn).D (profile s L)) := by
      field_simp
    rw [hs]
    unfold v at he
    linarith only [he,hm]

theorem lower {d : Data} (h : d.test b s p q = true) :
    (p:ℝ) / q < threshold := by
  rw [Data.test,Data.process_eq] at h
  obtain ⟨hn,hv,_,he⟩ := valid h
  exact Tiles.lower _ _ hv he

end Impact.Lag
