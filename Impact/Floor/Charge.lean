import Impact.Floor.Remove
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h t r s g L : ℝ} {w : Fin (n+1) → Mix}

theorem shorter (hh : 0 < h) (hr : r=1-h) (hp : 0 ≤ r) :
    rad r ≤ 1-h/2 := by
  have hs : Real.sqrt r ≤ 1 := by
    exact (Real.sqrt_le_sqrt (show r ≤ 1 by linarith)).trans (by norm_num)
  have hsq : rad r ^ 2 ≤ r := by
    rw [rad_root hp]
    exact mul_le_of_le_one_right hp hs
  nlinarith only [hr,hp,hsq,sq_nonneg h]

theorem Trial.D {m : ℕ} {p : Grid (Fin m)} {u : Fin m → Mix} (hu : Trial p u) :
    1/20000 ≤ p.D u ∧ p.D u ≤ 2 := by
  rw [Tiles.D_eq,hu.norm]
  constructor <;> linarith only [hu.size,hu.cap]

theorem restored (hw : Station h s g L w) (ht : Step n t)
    (hr : r=(n:ℝ)*h) (hx : |readX w (Fin.last n)| ≤ 1) :
    0 ≤ (equal (n+1) hw.step.nat).J w+
      threshold*rad r*(equal (n+1) hw.step.nat).D w+
        110000003*h*|readX w (Fin.last n)| := by
  let p := equal (n+1) hw.step.nat
  let q := equal n ht.nat
  let u := ret w
  let x := readX w (Fin.last n)
  have hn := hw.step
  obtain ⟨hrt,hs,hl⟩ := rescale hn ht hr
  have hp : 0 < r := by linarith
  have hnet : r*|net q u| = h*|x| := net_ret hn ht hrt hw.champ.bal
  have hb : r*q.D u ≤ p.D w := cost_ret hn ht hrt w
  have hD : q.D u ≤ 4 := by
    have he : p.D w ≤ 2 := hw.champ.D.2
    linarith only [hb,he,mul_le_mul_of_nonneg_right hl (q.D_nn u)]
  have hc : |net q u| ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    rw [hnet,mul_one]
    exact (mul_le_of_le_one_right hn.pos.le hx).trans (by linarith)
  have hj := repair q u (fun i => hw.x i.castSucc) (fun i => hw.z i.castSucc) hD hc
  have ha := mul_nonneg (mul_nonneg hp.le (rad_nn r)) hj
  have ht1 : threshold*rad r*(r*q.D u) ≤ threshold*rad r*p.D w :=
    mul_le_mul_of_nonneg_left hb (mul_nonneg threshold_nn (rad_nn _))
  have ht2 : rad r*(r*|net q u|) ≤ h*|x| := by
    rw [hnet]
    exact mul_le_of_le_one_left (mul_nonneg hn.pos.le (abs_nonneg _))
      ((shorter hn.pos hs hp.le).trans (by linarith only [hn.pos]))
  have hxr : -(3*|x|) ≤ x*lead h (readZ w) (Fin.last n) := by
    refine (abs_le.mp (show |x*lead h (readZ w) (Fin.last n)| ≤ 3*|x| from ?_)).1
    rw [abs_mul,mul_comm 3]
    exact mul_le_mul_of_nonneg_left (hw.before _) (abs_nonneg _)
  rw [bill_ret hn ht hrt]
  change 0 ≤ r*rad r*q.J u+h*(x*_)+threshold*rad r*p.D w+110000003*h*|x|
  linarith only [ha,ht1,ht2,mul_le_mul_of_nonneg_left hxr hn.pos.le]

theorem packet (hw : Station h s g L w) (hn : 0 < n) (hs : threshold - s ≤ h/1000) :
    1/10^20 ≤ |readX w (Fin.last n)| := by
  by_contra! hx
  let r : ℝ := n*h
  have ht := Step.of_nat hn
  obtain ⟨_,hr,hb⟩ := rescale hw.step ht (show r=(n:ℝ)*h from rfl)
  have hd := restored hw ht (show r=(n:ℝ)*h from rfl) (hx.le.trans (by norm_num))
  have hv := shorter hw.step.pos hr (by linarith)
  have h0 : h/200 ≤ s - threshold*rad r := by
    linarith only [hs,mul_le_mul_of_nonneg_left hv threshold_nn,hw.step.pos,
      mul_le_mul_of_nonneg_right Illustration.lower.le hw.step.pos.le]
  have hw1 := mul_le_mul h0 hw.champ.D.1 (by norm_num)
    ((by have hh := hw.step.pos; positivity : 0 ≤ h/200).trans h0)
  linarith only [hd,hw.champ.zero,hw1,mul_le_mul_of_nonneg_left hx.le hw.step.pos.le,hw.step.pos]

end Impact.Floor
