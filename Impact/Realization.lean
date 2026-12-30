import Impact.Pulse
/-!
Realizing a prescribed pair of local moments by an exactly balanced
continuous path, up to common factors tending to one.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


theorem pulse_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x = 0 ∨ y = 0) :
    root (x^2-y^2) = x-y ∧ |x^2-y^2| = x^2+y^2 ∧ (x^2-y^2)^2 = x^4+y^4 := by
  rcases h with rfl|rfl
  · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_sub,zero_add]
    rw [root_neg (neg_nonpos.mpr (sq_nonneg _)),neg_neg,Real.sqrt_sq hy,
      abs_neg, abs_of_nonneg (sq_nonneg _)]
    refine ⟨rfl,rfl,?_⟩
    ring
  · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,add_zero]
    rw [root_pos (sq_nonneg _),Real.sqrt_sq hx, abs_of_nonneg (sq_nonneg _)]
    refine ⟨rfl,rfl,?_⟩
    ring

def localRate (r : ℝ) (c : Cell) (w : Mix) : ℝ → ℝ :=
  fun t => (pulse r c.a c w.buy t)^2 - (pulse r (c.a + c.len*w.buy.d) c w.sell t)^2

theorem local_rate {r : ℝ} (hr : 0 < r) (c : Cell) (w : Mix) :
    let v := localRate r c w
    Continuous v ∧ (∀ t ∉ c.dom, v t = 0) ∧
      c.mass v = c.len * (shape 2 r * w.x) ∧
      c.mass (fun t => root (v t)) = c.len * (shape 1 r * w.z) ∧
      c.mass (fun t => v t ^ 2) + c.mass (fun t => |v t|) ≤ c.len * w.cost ∧
      ∀ t, |v t| ≤ w.buy.z^2 + w.sell.z^2 := by
  dsimp only
  let m := c.a + c.len*w.buy.d
  have hm : c.a ≤ m := le_add_of_nonneg_right (mul_nonneg c.pos.le w.buy.dn)
  have hend : m+c.len*w.sell.d ≤ c.b := by
    have h := mul_le_mul_of_nonneg_left w.space c.pos.le
    unfold m
    linarith [show c.len = c.b - c.a from rfl]
  have hm' : m ≤ c.b := (le_add_of_nonneg_right (mul_nonneg c.pos.le w.sell.dn)).trans hend
  let x := pulse r c.a c w.buy
  let y := pulse r m c w.sell
  rw [show localRate r c w = (fun t => x t ^ 2 - y t ^ 2) from rfl]
  have hx : Continuous x := pulse_cont _ _ _ _
  have hy : Continuous y := pulse_cont _ _ _ _
  have mx : ∀ k : ℕ, k ≠ 0 → c.mass (fun t => x t ^ k) =
      c.len * (w.buy.d * w.buy.z ^ k) * shape k r := pulse_moment hr c w.buy _ le_rfl hm'
  have my : ∀ k : ℕ, k ≠ 0 → c.mass (fun t => y t ^ k) =
      c.len * (w.sell.d * w.sell.z ^ k) * shape k r := pulse_moment hr c w.sell _ hm hend
  have hxy : ∀ t, x t = 0 ∨ y t = 0 := by
    intro t
    by_cases h : t ≤ m
    · exact Or.inr (pulse_zero hr (fun hh => hh.1.not_ge h))
    · exact Or.inl (pulse_zero hr (fun hh => h hh.2))
  have step := fun t => pulse_pair (pulse_nn _ _ _ _ _) (pulse_nn _ _ _ _ _) (hxy t)
  refine ⟨by fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hz : x t = 0 := pulse_zero hr (fun hh => ht ((Ioc_subset_Ioc le_rfl hm' : Ioc c.a m ⊆ c.dom) hh))
    have hw : y t = 0 := pulse_zero hr (fun hh => ht ((Ioc_subset_Ioc hm hend :
      Ioc m (m+c.len*w.sell.d) ⊆ c.dom) hh))
    simp [hz,hw]
  · rw [c.mass_sub (hx.pow 2) (hy.pow 2),mx 2 (by decide),my 2 (by decide), Mix.x, Side.p, Side.p]
    ring
  · have he := c.mass_congr (f:= fun t => root (x t ^ 2 - y t ^ 2))
      (g:=fun t => x t ^ 1 - y t ^ 1) (fun t _ => by simp only [pow_one]; exact (step t).1)
    rw [he,c.mass_sub (hx.pow 1) (hy.pow 1),mx 1 (by decide),my 1 (by decide),
      Mix.z,Side.q,Side.q]
    ring
  · have h4 := c.mass_congr (f:= fun t => (x t ^ 2 - y t ^ 2)^2)
      (g:=fun t => x t ^ 4 + y t ^ 4) (fun t _ => (step t).2.2)
    have h2 := c.mass_congr (f:= fun t => |x t ^ 2 - y t ^ 2|)
      (g:=fun t => x t ^ 2 + y t ^ 2) (fun t _ => (step t).2.1)
    rw [h4,h2,c.mass_add (hx.pow 4) (hy.pow 4),c.mass_add (hx.pow 2) (hy.pow 2),
      mx 4 (by decide),my 4 (by decide),mx 2 (by decide),my 2 (by decide),Mix.cost,mul_add]
    apply add_le_add
    · rw [← add_mul, ← mul_add]
      exact mul_le_of_le_one_right (mul_nonneg c.pos.le w.an) (shape_le _ _)
    · rw [← add_mul, ← mul_add]
      exact mul_le_of_le_one_right (mul_nonneg c.pos.le w.bn) (shape_le _ _)

  · intro t
    rw [(step t).2.1]
    exact add_le_add
      (pow_le_pow_left₀ (pulse_nn _ _ _ _ _)
        (mul_le_of_le_one_right w.buy.zn (cap_le _ _)) 2)
      (pow_le_pow_left₀ (pulse_nn _ _ _ _ _)
        (mul_le_of_le_one_right w.sell.zn (cap_le _ _)) 2)

theorem local_path {r : ℝ} (hr : 0 < r) (c : Cell) (w : Mix) :
    ∃ v : ℝ → ℝ, Continuous v ∧ (∀ t ∉ c.dom, v t = 0) ∧
      c.mass v = c.len * (shape 2 r * w.x) ∧
      c.mass (fun t => root (v t)) = c.len * (shape 1 r * w.z) ∧
      c.mass (fun t => v t ^ 2) + c.mass (fun t => |v t|) ≤ c.len * w.cost ∧
      ∀ t, |v t| ≤ w.buy.z^2 + w.sell.z^2 := by
  exact ⟨localRate r c w, local_rate hr c w⟩

namespace Tiles
variable {ι : Type} [Fintype ι] (p : Grid ι) (w : ι → Mix)

def play (r : ℝ) (t : ℝ) := ∑ i, localRate r (p.cell i) (w i) t

theorem play_spec (hw : p.Balanced w) {r : ℝ} (hr : 0 < r) :
    let v := p.play w r
    Round v ∧ expense v ≤ p.D w ∧
      (∀ i, (p.cell i).mass v = (p.cell i).len * (shape 2 r * (w i).x)) ∧
      ∀ i, (p.cell i).mass (fun t => root (v t)) = (p.cell i).len * (shape 1 r * (w i).z) := by
  classical
  let f := fun i => localRate r (p.cell i) (w i)
  have hf := fun i => local_rate hr (p.cell i) (w i)
  let v := p.play w r
  have hv : Continuous v := continuous_finset_sum _ (fun i _ => (hf i).1)
  have he : ∀ i, EqOn v (f i) (p.cell i).dom := by
    intro i t ht
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro j _ hji
    exact (hf j).2.1 t (fun h => hji ((p.cover t (p.inside i ht)).unique h ht))
  have hm : ∀ i, (p.cell i).mass v = (p.cell i).len * (shape 2 r * (w i).x) :=
    fun i => ((p.cell i).mass_congr (fun _ ht => he i ht)).trans (hf i).2.2.1
  refine ⟨⟨hv,?_⟩,?_,hm,?_⟩
  · rw [← p.sum_mass v (unit.intg hv)]
    simp_rw [hm,mul_left_comm (Cell.len _) (shape 2 r)]
    rw [← Finset.mul_sum,show ∑ i, (p.cell i).len * (w i).x = 0 from hw, mul_zero]
  · rw [expense,← p.sum_mass _ (unit.intg (hv.pow 2)),← p.sum_mass _ (unit.intg hv.abs),
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [(p.cell i).mass_congr (f:=fun t => v t ^ 2) (g:=fun t => f i t ^ 2)
        (fun _ ht => congrArg (· ^ 2) (he i ht)),
      (p.cell i).mass_congr (f:=fun t => |v t|) (g:=fun t => |f i t|)
        (fun _ ht => congrArg abs (he i ht))]
    exact (hf i).2.2.2.2.1
  · intro i
    exact ((p.cell i).mass_congr (g:=fun t => root (f i t)) (fun _ ht =>
      congrArg root (he i ht))).trans (hf i).2.2.2.1

theorem continuous_path (hw : p.Balanced w) {r : ℝ} (hr : 0 < r) :
    ∃ v, Round v ∧ expense v ≤ p.D w ∧
      (∀ i, (p.cell i).mass v = (p.cell i).len * (shape 2 r * (w i).x)) ∧
      ∀ i, (p.cell i).mass (fun t => root (v t)) = (p.cell i).len * (shape 1 r * (w i).z) := by
  exact ⟨p.play w r, p.play_spec w hw hr⟩

/-- Split every cell into n equal subcells. Use the same ramp on each active slot. -/
def playback (r : ℝ) (n : ℕ) (hn : 0 < n) : ℝ → ℝ :=
  (p.bind (fun i => uniform (p.cell i) n hn)).play (fun k => w k.1) r

theorem playback_spec {h : ℝ} (hp : p.Mesh h) (hw : p.Balanced w) {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 0 < n) :
    let v := p.playback w r n hn
    Round v ∧ expense v ≤ p.D w ∧
      |impact v - shape 2 r * shape 1 r * p.J w| ≤ F (2*(h/(n:ℝ))) * p.D w := by
  let q := fun i => uniform (p.cell i) n hn
  let u := fun k : ι × Fin n => w k.1
  have hu : (p.bind q).Balanced u := by
    unfold Balanced
    exact (p.sum_bind q (fun i => (w i).x)).trans hw
  have hd : (p.bind q).D u = p.D w := p.sum_bind q (fun i => (w i).cost)
  have hj : (p.bind q).J u = p.J w := p.mat_bind q (fun i => (w i).x) (fun i => (w i).z)
  have hmesh : (p.bind q).Mesh (h/(n:ℝ)) := by
    intro k
    change ((uniform (p.cell k.1) n hn).cell k.2).len ≤ _
    rw [uniform_len]
    exact div_le_div_of_nonneg_right (hp _) (by positivity)
  obtain ⟨hv,he,hx,hz⟩ := (p.bind q).play_spec u hu hr
  rw [hd] at he
  refine ⟨hv,he,?_⟩
  have ht := coarse _ hmesh hv.1 _ _ hx hz
  rw [mat_mul, show (p.bind q).mat (fun i => (u i).x) (fun i => (u i).z) = p.J w from hj] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left he (F_nn _))

theorem recover (hw : p.Balanced w) {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : 0 < n) :
    ∃ v, Round v ∧ expense v ≤ p.D w ∧
      |impact v - shape 2 r * shape 1 r * p.J w| ≤ F (2*(1/(n:ℝ))) * p.D w := by
  have hp : p.Mesh 1 := fun i => (p.len_le i).trans_eq unit_len
  exact ⟨p.playback w r n hn, p.playback_spec w hp hw hr n hn⟩

end Tiles
end Impact
