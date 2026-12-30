import Impact.Floor.Speed
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix} {i j : Fin n}

theorem factor_sq (hn : Step n h) (i : Fin n) (b : Fin 2) :
    (base h i + signB b*amp h i)^2 = 1 + signB b*(2*base h i*amp h i) := by
  unfold signB
  split <;> linarith only [hn.base_sq i]

theorem moved_x (hn : Small n h) (w : Fin n → Mix) (i : Fin n) (b : Fin 2) :
    (moved hn w (i,b)).x = readX w i + signB b*dx h w i := by
  simp only [moved,readX,dx,Mix.x,Side.p,Mix.mul,Side.mul,mul_pow,factor_sq hn.toStep]
  ring

theorem moved_z (hn : Small n h) (w : Fin n → Mix) (i : Fin n) (b : Fin 2) :
    (moved hn w (i,b)).z = readZ w i + signB b*dz h w i+ez h w i := by
  simp only [moved,readZ,dz,ez,Mix.z,Side.q,Mix.mul,Side.mul]
  ring

theorem moved_cost (hn : Small n h) (w : Fin n → Mix) (i : Fin n) (b : Fin 2) :
    (moved hn w (i,b)).cost = (1+signB b*(2*base h i*amp h i))^2*(w i).a +
      (1+signB b*(2*base h i*amp h i))*(w i).b := by
  have he : (base h i + signB b*amp h i)^4 = (1+signB b*(2*base h i*amp h i))^2 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,factor_sq hn.toStep]
  simp only [moved,Mix.cost,Mix.a,Mix.b,Side.p,Side.e,Mix.mul,Side.mul,mul_pow,
    he,factor_sq hn.toStep]
  ring

theorem moved_bal (hn : Small n h) (hb : (equal n hn.nat).Balanced w) :
    (duo hn.toStep).Balanced (moved hn w) := by
  unfold Tiles.Balanced
  rw [Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hb
  simp only [Fin.sum_univ_two,len_duo,len hn.toStep,moved_x,signB_zero,signB_one,readX]
  ring

theorem moved_D (hn : Small n h) (hw : Station h s g L w) :
    (duo hn.toStep).D (moved hn w) ≤
      (equal n hn.nat).D w + 10^17*h^2*(∑ i : Fin n, amp h i) := by
  rw [Tiles.D,Fintype.sum_prod_type,Tiles.D,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Fin.sum_univ_two,len_duo,len hn.toStep,moved_cost,signB_zero,signB_one]
  rw [Mix.cost]
  have ha := hn.toStep.amp_sq i
  have he : base h i^2 ≤ 1 := pow_le_one₀ (base_nn h i) (hn.toStep.base_le i)
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right he (sq_nonneg (amp h i)) |>.trans
      (by rw [one_mul];exact ha)) (hw.a i) (w i).an
      (mul_nonneg hn.pos.le (hn.toStep.range_amp _).1)) hn.pos.le
  linarith only [hb,mul_nonneg (sq_nonneg h) (hn.toStep.range_amp i).1]

end Impact.Floor
