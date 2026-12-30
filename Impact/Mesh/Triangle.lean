import Impact.Mesh.Roots
/-! Three winning levels enclose a triangle of small area in the
(signed rate, signed root speed) plane. -/
noncomputable section
namespace Impact.Mesh
open Choice
variable {a b c y q δ : ℝ}

def turn (x z y w u v : ℝ) := (x-y)*(v-w)-(z-w)*(u-y)

def area (a b c : ℝ) := |turn (billRate a) a (billRate b) b (billRate c) c|

theorem swap12 : area a b c = area b a c := by
  unfold area
  rw [← abs_neg (turn (billRate b) b (billRate a) a (billRate c) c)]
  congr 1
  unfold turn
  ring

theorem swap23 : area a b c = area a c b := by
  unfold area
  rw [← abs_neg (turn (billRate a) a (billRate c) c (billRate b) b)]
  congr 1
  unfold turn
  ring

theorem mirror : area a b c = area (-a) (-b) (-c) := by
  simp only [area,billRate,abs_neg,turn]
  congr 1
  ring

theorem area_le {m : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hm : b ≤ m) (hc : |c| ≤ m) :
    area a b c ≤ 6*((b-a)*m^2) := by
  have h := ha.trans hb
  have ht := h.trans hm
  have he : |c-a| ≤ 2*m := by
    calc
      _ ≤ |c|+|a| := abs_sub _ _
      _ ≤ 2*m := by rw [abs_of_nonneg ha]; linarith
  have hf : |c*|c|-a^2| ≤ 2*m^2 := by
    calc
      _ ≤ |c*(|c|)| + |a^2| := abs_sub _ _
      _ ≤ 2*m^2 := by
        rw [abs_mul,abs_abs,abs_of_nonneg (sq_nonneg a),← sq]
        linarith only [pow_le_pow_left₀ (abs_nonneg c) hc 2,pow_le_pow_left₀ ha (hb.trans hm) 2]
  have hg : |(b+a)*(c-a)-(c*|c|-a^2)| ≤ 6*m^2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (add_nonneg h ha)]
    have hi : b+a ≤ 2*m := by linarith
    linarith only [hf,mul_le_mul hi he (abs_nonneg _) (by positivity)]
  rw [swap12]
  unfold area turn billRate
  rw [abs_of_nonneg ha,abs_of_nonneg h,
    show (b*b-a*a)*(c-a)-(b-a)*(c*|c|-a*a) =
      (b-a)*((b+a)*(c-a)-(c*|c|-a^2)) by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hb)]

theorem area_two (wa : Active y q δ a) (wb : Active y q δ b) (wc : Active y q δ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : area a b c ≤ 60000*δ := by
  wlog hab : a ≤ b generalizing a b
  · rw [swap12]
    exact this wb wa hb ha (le_of_not_ge hab)
  have hd : 0 ≤ δ := by
    obtain ⟨_,_,_,_,h,_⟩ := wa
    exact (abs_nonneg _).trans h
  rcases hab.eq_or_lt with he|ht
  · subst b
    simpa [area,turn] using (show 0 ≤ 60000*δ by positivity)
  have hp := ha.trans_lt ht
  obtain ⟨hs,hl⟩ := sep wa wb ha hab hp
  rcases le_total |c| b with hc|hc
  · linarith only [area_le ha hab le_rfl hc,hs]
  rcases le_total c 0 with h|h
  · rw [abs_of_nonpos h] at hc
    have hu := hl (-c) hc (by simpa using wc)
    have hv := area_le ha hab hc (c:=c) (abs_of_nonpos h).le
    linarith only [hu,hv]
  · rw [abs_of_nonneg h] at hc
    rw [swap23]
    have e := sep wa wc ha (hab.trans hc) (hp.trans_le hc)
    linarith only [area_le ha (hab.trans hc) le_rfl ((abs_of_nonneg hb).trans_le hc),e.1]

theorem area_all (wa : Active y q δ a) (wb : Active y q δ b) (wc : Active y q δ c) :
    area a b c ≤ 60000*δ := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · exact area_two wa wb wc ha hb
  · rcases le_total 0 c with hc|hc
    · rw [swap23]
      exact area_two wa wc wb ha hc
    · rw [mirror,swap12,swap23]
      exact area_two wb.rev wc.rev wa.rev (neg_nonneg.mpr hb) (neg_nonneg.mpr hc)
  · rcases le_total 0 c with hc|hc
    · rw [swap12,swap23]
      exact area_two wb wc wa hb hc
    · rw [mirror,swap23]
      exact area_two wa.rev wc.rev wb.rev (neg_nonneg.mpr ha) (neg_nonneg.mpr hc)
  · rw [mirror]
    exact area_two wa.rev wb.rev wc.rev (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)

end Impact.Mesh
