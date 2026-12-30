import Impact.Floor.Repair
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h t r s g L : ℝ} {w : Fin (n+1) → Mix}

def ret (w : Fin (n+1) → Mix) (i : Fin n) : Mix := w i.castSucc

theorem rescale (hn : Step (n+1) h) (ht : Step n t) (hr : r=(n:ℝ)*h) :
    r*t=h ∧ r=1-h ∧ 1/2 ≤ r := by
  have he := hn.eq
  push_cast at he
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast ht.nat
  have h2 := mul_le_mul_of_nonneg_right h1 hn.pos.le
  exact ⟨by rw [hr,mul_right_comm,ht.eq,one_mul],by linarith,by linarith⟩

theorem retained (hn : Step (n+1) h) (ht : Step n t) (hrt : r*t=h)
    (w : Fin (n+1) → Mix) (f : Mix → ℝ) :
    (∑ i, ((equal (n+1) hn.nat).cell i).len * f (w i)) =
    r*(∑ i, ((equal n ht.nat).cell i).len * f (ret w i))+h*f (w (Fin.last n)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [len hn,len ht,Finset.mul_sum,←mul_assoc,hrt,ret]

theorem net_ret (hn : Step (n+1) h) (ht : Step n t) (hrt : r*t=h)
    (hb : (equal (n+1) hn.nat).Balanced w) :
    r*|net (equal n ht.nat) (ret w)|=h*|readX w (Fin.last n)| := by
  change (∑ i, ((equal (n+1) hn.nat).cell i).len * Mix.x (w i))=0 at hb
  rw [retained hn ht hrt] at hb
  have hp : 0 < r := pos_of_mul_pos_left (hn.pos.trans_eq hrt.symm) ht.pos.le
  rw [← abs_of_pos hp,← abs_mul,net,show r*_ = -_ from eq_neg_of_add_eq_zero_left hb,
    abs_neg,abs_mul,abs_of_pos hn.pos,readX]

theorem cost_ret (hn : Step (n+1) h) (ht : Step n t) (hrt : r*t=h)
    (w : Fin (n+1) → Mix) :
    r*(equal n ht.nat).D (ret w) ≤ (equal (n+1) hn.nat).D w := by
  rw [Tiles.D,Tiles.D,retained hn ht hrt]
  exact le_add_of_nonneg_right (mul_nonneg hn.pos.le (Mix.cn _))

theorem lead_ret (hrt : r*t=h) (w : Fin (n+1) → Mix) (i : Fin n) :
    lead h (readZ w) i.castSucc = rad r * lead t (readZ (ret w)) i := by
  rw [lead,Fin.sum_univ_castSucc,weight_zero (show
    (i.castSucc:ℤ)-(Fin.last n:ℤ)<0 by change (i:ℤ)-(n:ℤ)<0;omega)]
  rw [zero_mul,add_zero,←hrt,rad_mul,mul_assoc];rfl

theorem bill_ret (hn : Step (n+1) h) (ht : Step n t) (hrt : r*t=h)
    (w : Fin (n+1) → Mix) :
    (equal (n+1) hn.nat).J w = r*rad r*(equal n ht.nat).J (ret w)+
      h*(readX w (Fin.last n)*lead h (readZ w) (Fin.last n)) := by
  rw [Tiles.J,Tiles.J,front hn,front ht,Fin.sum_univ_castSucc,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change h*(readX (ret w) i*lead h (readZ w) i.castSucc) =
    r*rad r*(t*(readX (ret w) i*lead t (readZ (ret w)) i))
  rw [lead_ret hrt,←hrt];ring

end Impact.Floor
