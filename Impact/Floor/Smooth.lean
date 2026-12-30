import Impact.Floor.Isolate
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix}
variable {i j : Fin n}

structure Regular (h s g L : ℝ) (w : Fin n → Mix) : Prop extends Station h s g L w where
  positive : ∀ i, Late h i → 1/10^13 ≤ readZ w i
  square : ∀ i, Late h i → readX w i = readZ w i ^ 2
  win : ∀ i, Late h i → Wins (Y h g L w i) (Q h g w i) (readZ w i)

theorem regular (hn : Step (n+1) h) (he : s=Ritter.grid_threshold (n+1) hn.nat)
    (hk : 0 < n) (hs : threshold - s ≤ h/1000) (hh : h ≤ 1/10^104) :
    ∃ g L, ∃ w : Fin (n+1) → Mix, Regular h s g L w := by
  obtain ⟨a,b,v,hv,hx⟩ := oriented hn he hk hs
  have ht : Late h (Fin.last n) := by simpa [Late,toEnd] using hh
  have hd := deep (hv.min _) (ht.field hv) hx
  have hb (j : Fin (n+1)) (hj : Late h j) :=
    regime (hv.min j) (by linarith only [hd,(abs_le.mp (hj.move ht hv)).2]) (hj.field hv)
  exact ⟨a,b,v,hv,fun i hi => (hb i hi).2.2.1,fun i hi => (hb i hi).2.2.2.1,
    fun i hi => (hb i hi).2.2.2.2⟩

theorem Regular.volume (hw : Regular h s g L w) (hi : Late h i) :
    1/10^26 ≤ readX w i := by
  rw [hw.square i hi]
  exact (show (1:ℝ)/10^26 ≤ (1/10^13)^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (hw.positive i hi) 2)

theorem Regular.z_move (hw : Regular h s g L w) (hi : Late h i) (hj : Late h j) :
    |readZ w i-readZ w j| ≤ 10^44 * distR h i j := by
  have h1 := hw.positive i hi
  have h2 := hw.positive j hj
  have hp : (0:ℝ) < 1/10^13 := by norm_num
  have hk := (hw.win i hi).same (hw.win j hj) hp
    (h1.trans (le_abs_self _)) (h2.trans (le_abs_self _))
    (hw.z i) (hw.z j) (iff_of_true (hp.trans_le h1) (hp.trans_le h2))
    (hw.y_move i j) (hw.q_move i j)
  rw [abs_sub_comm]
  apply hk.trans
  rw [div_le_iff₀ (by have ht := Ritter.strict_pos; positivity)]
  have hd : 0 ≤ distR h i j := rad_nn _
  linarith only [hd,mul_le_mul_of_nonneg_right Illustration.lower.le hd]

theorem Regular.x_move (hw : Regular h s g L w) (hi : Late h i) (hj : Late h j) :
    |readX w i-readX w j| ≤ 10^49 * distR h i j := by
  rw [hw.square i hi,hw.square j hj,sq_sub_sq,abs_mul]
  have hy := (abs_add_le _ _).trans (add_le_add (hw.z i) (hw.z j))
  linarith only [mul_le_mul hy (hw.z_move hi hj) (abs_nonneg _) (by norm_num),
    show 0 ≤ distR h i j from rad_nn _]

end Impact.Floor
