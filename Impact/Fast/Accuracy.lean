import Impact.Fast.Search
import Impact.Series
/-! An independent rational lower estimate with the same geometric error
as the direct series. The algorithm works on retained prefixes only. -/
namespace Impact.Fast
open Net

def precision (k : ℕ) := 12*8^k
def estimate (k : ℕ) : ℚ :=
  if k = 0 then 0 else search k (size (N k)) (precision k) - 1/(precision k:ℚ)

noncomputable section
def grid (k : ℕ) := equal (N k) (N_pos k)
def err (k : ℕ) := (N k:ℝ)*delta k
def margin (k : ℕ) := (search k (size (N k)) (precision k):ℝ) + 1/precision k

variable {k : ℕ}
theorem prec_pos (k : ℕ) : 0 < precision k := by unfold precision; positivity

theorem margin_range (k : ℕ) : margin k ∈ Set.Icc (0:ℝ) 1 := by
  have h1 : (12:ℝ) ≤ precision k := by
    unfold precision
    push_cast
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=k)]
  have hh : 1/(precision k:ℝ) ≤ 1/12 := one_div_le_one_div_of_le (by norm_num) h1
  unfold margin
  refine ⟨add_nonneg (peak_dominates _ _ _).1 (by positivity),?_⟩
  linarith only [search_upper k (size (N k)) (prec_pos k),hh,threshold_basic]

theorem approx {w : Index k → Mix} (hw : Normal w) :
    ∃ v : Index k → Mix, (grid k).price v ≤ margin k ∧
      (grid k).A v ≤ (grid k).A w + err k ∧
      (grid k).B v ≤ (grid k).B w ∧
      (grid k).J v ≤ (grid k).J w + 4*(1/(N k:ℝ)^3) + err k := by
  have hn := N_pos k
  have h1 : 1/(N k:ℝ)^3 ≤ 1 :=
    div_le_self zero_le_one (one_le_pow₀ (by exact_mod_cast hn : (1:ℝ) ≤ N k))
  obtain ⟨c,hc,hl,hr,ha,hb,hj⟩ := packed hn hw (resolution hn) (by positivity) h1
  let g : Pair (size (N k)) := (⟨count c.1,Nat.lt_succ_of_le hl⟩,⟨count c.2,Nat.lt_succ_of_le hr⟩)
  have ht : Fits g (word c) := ⟨rfl,rfl⟩
  obtain ⟨u,hm,hu,hA,hB,hJ⟩ := survives g (word c) hc ht
  refine ⟨book (encode u) hu,price_le_search (prec_pos k) hm hu,
    hA.trans (add_le_add_right ha _),hB.le.trans hb,?_⟩
  exact hJ.trans (add_le_add_right (sub_le_iff_le_add'.mp hj) _)

theorem pruning_loss {w : Index k → Mix} (hw : Normal w) (t : ℝ) :
    err k * (t^2 + t) ≤ (1/(8*(N k:ℝ))) * (t^2 * (grid k).A w + (grid k).B w) := by
  have hn : 0 < (N k:ℝ) := by exact_mod_cast N_pos k
  have ha := (grid k).variance w
  have hb : (grid k).B w = 2/(N k:ℝ) := normal_B (N_pos k) hw
  rw [hb] at ha
  have h1 : err k*t^2 ≤ (1/(16*(N k:ℝ))) * (t^2 * (grid k).A w + (grid k).B w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left ha (sq_nonneg t)) _) (by positivity))
    rw [hb,err,delta]
    field_simp
    linarith
  have h2 := normal_scale (N_pos k) hw t
  change t*(4*(1/(N k:ℝ)^3)) ≤ (1/(N k:ℝ)) * (t^2 * (grid k).A w + (grid k).B w) at h2
  rw [show err k = (4*(1/(N k:ℝ)^3))/16 by rw [err,delta];field_simp;ring] at h1 ⊢
  linear_combination h1 + h2/16

theorem safety (k : ℕ) :
    Safe ((margin k + 1/(N k:ℝ) + 1/(8*(N k:ℝ))) + F (2*(1/(N k:ℝ)))) := by
  have hs := margin_range k
  apply normalized_upper (N_pos k) (add_nonneg (add_nonneg hs.1 (by positivity)) (by positivity))
  intro w hw t ht
  obtain ⟨v,hv,ha,hb,hj⟩ := approx hw
  have hc := (grid k).price_bound v hv t ht
  have hp := normal_scale (N_pos k) hw t
  have hq := pruning_loss hw t
  have hr : margin k*(t^2*err k) ≤ t^2*err k :=
    mul_le_of_le_one_left (by unfold err delta;positivity) hs.2
  change t*(4*(1/(N k:ℝ)^3)) ≤ (1/(N k:ℝ)) * (t^2 * (grid k).A w + (grid k).B w) at hp
  change 0 ≤ t * (grid k).J w + _ * (t^2 * (grid k).A w + (grid k).B w)
  linarith only [hc,hp,hq,hr,mul_le_mul_of_nonneg_left hj ht,
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg t)) hb) hs.1]

theorem estimate_bounds (k : ℕ) :
    (estimate k:ℝ) ≤ threshold ∧ threshold ≤ (estimate k:ℝ) + 4 * (1/8:ℝ)^k := by
  by_cases hk : k = 0
  · subst k
    rw [estimate,if_pos rfl,Rat.cast_zero,pow_zero]
    exact ⟨threshold_nn,by linarith only [threshold_basic]⟩
  have h := threshold_le (safety k)
  have h' := search_upper k (size (N k)) (prec_pos k)
  rw [F,posPow_of_nonneg _ (by positivity),← mul_div_assoc (2:ℝ),mul_one,margin] at h
  rw [estimate,if_neg hk,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  have h1 : 1/(precision k:ℝ) = 1/12*(1/8:ℝ)^k := by
    simp only [precision,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,div_pow,one_pow]
    ring
  have h2 : 1/(8*(N k:ℝ)) ≤ 1/8*(1/8:ℝ)^k := by
    rw [div_pow,one_pow,one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    unfold N;push_cast
    gcongr;norm_num
  have h3 := Series.mesh_cost k
  rw [show (16:ℝ)^k = (N k:ℝ) by simp [N]] at h3
  constructor
  · linarith only [h']
  · linarith only [h,h1,h2,h3,show 0 ≤ (1/8:ℝ)^k by positivity]

open Filter Topology
theorem limit : Tendsto (fun k => (estimate k:ℝ)) atTop (𝓝 threshold) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/8:ℝ)) (by norm_num) (by norm_num)
  have hu : Tendsto (fun k => 4*(1/8:ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 4
  have he := squeeze_zero (f:=fun k => threshold-(estimate k:ℝ))
    (fun k => sub_nonneg.mpr (estimate_bounds k).1)
    (fun k => by linarith only [(estimate_bounds k).2]) hu
  simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x:=threshold)).sub he

theorem characterization (s : ℝ) :
    RitterSafe s ↔ ∀ k, (estimate k:ℝ) ≤ s := by
  rw [exact_cut]
  exact ⟨fun h k => (estimate_bounds k).1.trans h,fun h => le_of_tendsto' limit h⟩

end
end Impact.Fast
