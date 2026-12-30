import Impact.Clock.Retiming
import Impact.Clock.Factors
/-! Exact expression for a two-piece perturbation at any small stretch. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

def raw (m : ℝ → Mix) := integrand (X m) (Z m)
def memory (m : ℝ → Mix) (c : ℝ) := stretch (1/2) (-1/4)
  (fun p : ℝ × ℝ => front c p.2 - c) (fun p => portion c p - c) (raw m)
def outlay (m : ℝ → Mix) (c : ℝ) :=
  stretch (-1) 0 (fun t => front c t - c) (fun _ => 0) (square m)
def total (m : ℝ → Mix) (c e : ℝ) :=
  (∫ p, memory m c e p ∂rect unit unit) + threshold*((∫ t, outlay m c e t ∂μ) + B m)

variable {m : ℝ → Mix} {c e M : ℝ}

theorem memory_ig (hm : Schedule M m) (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) :
    Integrable (memory m c e) (rect unit unit) :=
  wt_ig _ _ (hm.x.ig_form hm.z _ _) (((front_meas c).comp measurable_snd).sub measurable_const)
    ((portion_meas c).sub measurable_const) (fun _ => centered (front_mem _ _) hc)
    (fun _ => centered (portion_mem _ _) hc) he

theorem kern_warp (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) (t u : ℝ) :
    G (warp c e t - warp c e u) = G (t-u) * (modulate (portion c (t,u)-c) e)^(-1/4:ℝ) := by
  rcases lt_or_ge u t with h|h
  · have h1 := sub_pos.mpr h
    have h2 := mod_pos (centered (portion_mem c (t,u)) hc) he
    rw [warp_diff c e h,G,posPow_of_nonneg _ (mul_pos h1 h2).le,posPow_of_nonneg _ h1.le,
      Real.mul_rpow h1.le h2.le]
  rw [G_zero (sub_nonpos.mpr ((warp_mono hc he).monotone h)),G_zero (sub_nonpos.mpr h),zero_mul]

theorem one_pair (m : ℝ → Mix) (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) (t u : ℝ) :
    slope c e t * (slope c e u * raw (retime m c e) (warp c e t, warp c e u)) =
    memory m c e (t,u) := by
  have h1 : slope c e t * X (retime m c e) (warp c e t) = X m t := by
    rw [X,at_warp hc he];exact (products _ (slope_pos hc he _)).1
  have h2 : slope c e u * Z (retime m c e) (warp c e u) = Real.sqrt (slope c e u)*Z m u := by
    rw [Z,at_warp hc he];exact (products _ (slope_pos hc he _)).2.1
  rw [Real.sqrt_eq_rpow] at h2
  simp only [memory,raw,stretch,integrand,kern,kern_warp hc he,wt]
  calc
    _ = (G (t-u)*(modulate (portion c (t,u)-c) e)^(-1/4:ℝ)) *
      ((slope c e t * X (retime m c e) (warp c e t)) *
        (slope c e u * Z (retime m c e) (warp c e u))) := by ring
    _ = _ := by rw [h1,h2,slope];ring

theorem impact (hm : Schedule M m) (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) :
    I (retime m c e) = ∫ p, memory m c e p ∂rect unit unit := by
  have ht := legal hm hc he
  rw [I,form,integral_prod _ (ht.x.ig_form ht.z _ _),
    integral_prod _ (memory_ig hm hc he),subst hc he]
  apply integral_congr_ae
  filter_upwards with t
  rw [subst hc he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  exact one_pair _ hc he _ _

theorem identity (hm : Schedule M m) (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) :
    total m c e = I (retime m c e)+threshold*(A (retime m c e)+B (retime m c e)) := by
  rw [total,impact hm hc he,(fees m hc he).1,(fees m hc he).2]
  simp only [outlay,stretch,wt,Real.rpow_zero,one_mul,Real.rpow_neg_one,slope,mul_comm]

theorem origin (m : ℝ → Mix) (c : ℝ) : total m c 0 = I m+threshold*(A m+B m) := by
  simp only [total,memory,outlay,stretch,wt,modulate,zero_mul,add_zero,Real.one_rpow,one_mul]
  rfl

end Impact.Clock
