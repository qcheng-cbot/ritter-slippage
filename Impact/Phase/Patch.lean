import Impact.Phase.Extension
/-! Local representation of any optimum away from a zero of its backward
field. The two positive auxiliary profiles are extended from the respective
sets of active times and never used as optimizers off those sets. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Strict Choice
open Relax hiding cut reflect

def share (m : ℝ → Mix) (t : ℝ) := (m t).buy.d
def blend (p a b : ℝ) := p*a - (1-p)*b

structure Active (w : Mix) (a b y q : ℝ) : Prop where
  full : w.buy.d + w.sell.d = 1
  buy : 0 < w.buy.d → w.buy.z = a ∧ Wins y q a
  sell : 0 < w.sell.d → w.sell.z = b ∧ Wins y q (-b)

structure Patch (m : ℝ → Mix) (a b : ℝ → ℝ) (L c R d l M K : ℝ) : Prop where
  x : Relax.Field M (X m)
  z : Relax.Field M (Z m)
  p : Relax.Field 1 (share m)
  radius : 0 < R
  margin : 0 < d
  inside : ∀ t ∈ win c (2*R), d ≤ t ∧ d ≤ 1-t
  plus : Band a l M K
  minus : Band b l M K
  ok : ∀ᵐ t : ℝ, t ∈ win c (2*R) →
    Active (m t) (a t) (b t) (past (Z m) t+L) (future (X m) t)

variable {m : ℝ → Mix} {a b : ℝ → ℝ} {L c R d l M K t u D : ℝ}

theorem Active.repr {w : Mix} {a b y q : ℝ} (h : Active w a b y q) :
    w.z = blend w.buy.d a b ∧ w.x = blend w.buy.d (a^2) (b^2) := by
  have hp : 1-w.buy.d = w.sell.d := by linarith only [h.full]
  simp only [Mix.z,Mix.x,Side.q,Side.p,blend,hp]
  rcases w.buy.dn.eq_or_lt with e|e <;> rcases w.sell.dn.eq_or_lt with k|k
  · simp [←e,←k]
  · simp [←e,(h.sell k).1]
  · simp [←k,(h.buy e).1]
  simp [(h.buy e).1,(h.sell k).1]

theorem Patch.mem (h : Patch m a b L c R d l M K) (ht : t ∈ win c (2*R)) :
    t ∈ Icc (0:ℝ) 1 :=
  ⟨h.margin.le.trans (h.inside t ht).1,by linarith only [h.margin,(h.inside t ht).2]⟩

theorem Patch.vol (h : Patch m a b L c R d l M K) (ht : t ∈ win c (2*R)) :
    t ∈ unit.dom :=
  ⟨h.margin.trans_le (h.inside t ht).1,(h.mem ht).2⟩

theorem cap {N : ℝ} (h : Schedule N m) :
    ∃ M : ℝ, 0 < M ∧ N ≤ M ∧ Relax.Field M (X m) ∧ Relax.Field M (Z m) := by
  obtain ⟨B,hB,hx,hz⟩ := common (x:=X m) (z:=Z m) ⟨_,h.x⟩ ⟨_,h.z⟩
  exact ⟨max B N,hB.trans_le (le_max_left _ _),le_max_right _ _,
    ⟨hx.meas,fun t => (hx.bound _).trans (le_max_left _ _)⟩,
    ⟨hz.meas,fun t => (hz.bound _).trans (le_max_left _ _)⟩⟩

theorem levels (hz : Relax.Field M (Z m)) (hM : 0 < M)
    (hc : c ∈ Ioo (0:ℝ) 1) (hq : future (X m) c ≠ 0) (L : ℝ) :
    ∃ l, 0 < l ∧ l ≤ M ∧ ∀ t ∈ Icc (0:ℝ) 1,
      |future (X m) c|/2 ≤ |future (X m) t| →
      ∀ z, |z| ≤ M → Wins (past (Z m) t+L) (future (X m) t) z → l ≤ |z| := by
  let D := 4*M+|past (Z m) c+L|
  have hd : 0 < D := by unfold D;positivity
  refine ⟨min M ((|future (X m) c|/2)/slopeCeiling D),
    lt_min hM (div_pos (half_pos (abs_pos.mpr hq)) (slope_pos hd)),min_le_left _ _,?_⟩
  intro t ht hf z hzm hw
  have hu : Real.sqrt |t-c| ≤ 1 := by
    rw [Real.sqrt_le_iff];refine ⟨zero_le_one,?_⟩
    rw [abs_le];constructor <;> linarith [ht.1,ht.2,hc.1,hc.2]
  have hy := (past_mod hz (Ioo_subset_Icc_self hc) ht).trans
    (mul_le_of_le_one_right (by positivity) hu)
  have hv : |past (Z m) t+L| ≤ D := by
    have he := abs_sub_abs_le_abs_sub (past (Z m) t+L) (past (Z m) c+L)
    rw [add_sub_add_right_eq_sub,abs_sub_comm] at he
    unfold D;linarith
  exact (min_le_right _ _).trans
    (hw.away hd (hzm.trans (by unfold D;linarith [abs_nonneg (past (Z m) c+L)])) hv hf)

theorem alike {r s : ℝ} (hx : Relax.Field M (X m)) (hz : Relax.Field M (Z m)) (hl : 0 < l)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hr : l ≤ |r| ∧ |r| ≤ M) (hs : l ≤ |s| ∧ |s| ≤ M)
    (he : 0 < r ↔ 0 < s)
    (h1 : Wins (past (Z m) t+L) (future (X m) t) r)
    (h2 : Wins (past (Z m) u+L) (future (X m) u) s) :
    |s-r| ≤ rootK M l * rad (u-t) := by
  have hy : |past (Z m) t+L-(past (Z m) u+L)| ≤ 3*M*rad (u-t) := by
    rw [add_sub_add_right_eq_sub]
    exact pot' hz ht hu
  refine (h1.same h2 hl hr.1 hs.1 hr.2 hs.2 he hy (pot hx ht hu)).trans_eq ?_
  unfold rootK;ring

theorem patch (hh : Schedule D m)
    (hL : ∀ᵐ t ∂μ, Minimum (past (Z m) t+L) (future (X m) t) (m t))
    (hc : c ∈ Ioo (0:ℝ) 1) (hq : future (X m) c ≠ 0) :
    ∃ a b R d l M K, Patch m a b L c R d l M K := by
  obtain ⟨M,hM,hm,hx,hz⟩ := cap hh
  obtain ⟨R,d,hR,hd,_,hi,hf⟩ := safe hx zero_lt_one hc hq
  obtain ⟨l,hl,hU,hb⟩ := levels hz hM hc hq L
  let P := {t | t ∈ win c (2*R) ∧ Wins (past (Z m) t+L) (future (X m) t) (m t).buy.z}
  let N := {t | t ∈ win c (2*R) ∧ Wins (past (Z m) t+L) (future (X m) t) (-(m t).sell.z)}
  have hw (t) (ht : t ∈ win c (2*R)) : t ∈ Icc (0:ℝ) 1 :=
    ⟨hd.le.trans (hi t ht).1,by linarith only [hd,(hi t ht).2]⟩
  have hP (t) (ht : t ∈ P) : l ≤ (m t).buy.z ∧ (m t).buy.z ≤ M := by
    have he := (hh.buy.level.bound t).trans hm
    have hy := hb t (hw t ht.1) (hf t ht.1) _ he ht.2
    change |(m t).buy.z| ≤ M at he
    rw [abs_of_nonneg (m t).buy.zn] at hy he
    exact ⟨hy,he⟩
  have hN (t) (ht : t ∈ N) : l ≤ (m t).sell.z ∧ (m t).sell.z ≤ M := by
    have he : |-(m t).sell.z| ≤ M := (abs_neg _).trans_le ((hh.sell.level.bound t).trans hm)
    have hy := hb t (hw t ht.1) (hf t ht.1) _ he ht.2
    rw [abs_neg,abs_of_nonneg (m t).sell.zn] at hy he
    exact ⟨hy,he⟩
  have kp := rootK_pos hl hM
  have h1 (t) (ht : t ∈ P) (u) (hu : u ∈ P) :
      |(m u).buy.z-(m t).buy.z| ≤ rootK M l * rad (u-t) := by
    apply alike hx hz hl (hw _ ht.1) (hw _ hu.1) _ _ _ ht.2 hu.2
    · rw [abs_of_nonneg (m t).buy.zn];exact hP t ht
    · rw [abs_of_nonneg (m u).buy.zn];exact hP u hu
    exact iff_of_true (hl.trans_le (hP t ht).1) (hl.trans_le (hP u hu).1)
  have h2 (t) (ht : t ∈ N) (u) (hu : u ∈ N) :
      |(m u).sell.z-(m t).sell.z| ≤ rootK M l * rad (u-t) := by
    rw [abs_sub_comm,← neg_sub_neg (m u).sell.z (m t).sell.z]
    apply alike hx hz hl (hw _ ht.1) (hw _ hu.1) _ _ _ ht.2 hu.2
    · rw [abs_neg,abs_of_nonneg (m t).sell.zn];exact hN t ht
    · rw [abs_neg,abs_of_nonneg (m u).sell.zn];exact hN u hu
    exact iff_of_false (not_lt.mpr (neg_nonpos.mpr (m t).sell.zn))
      (not_lt.mpr (neg_nonpos.mpr (m u).sell.zn))
  obtain ⟨a,ha,ha'⟩ := extend (v:=fun t => (m t).buy.z) hl hU kp hP h1
  obtain ⟨b,hb',hb''⟩ := extend (v:=fun t => (m t).sell.z) hl hU kp hN h2
  refine ⟨a,b,R,d,l,M,_,hx,hz,hh.buy.share,hR,hd,hi,ha,hb',?_⟩
  filter_upwards [(ae_restrict_iff' unit.meas).mp hL] with t ht
  intro ht'
  have hg := ht ⟨hd.trans_le (hi _ ht').1,(hw _ ht').2⟩
  refine ⟨hg.full (abs_pos.mp ((half_pos (abs_pos.mpr hq)).trans_le (hf t ht'))),?_,?_⟩
  · intro he
    rw [ha' t ⟨ht',hg.buy he⟩]
    exact ⟨rfl,hg.buy he⟩
  intro he
  rw [hb'' t ⟨ht',hg.sell he⟩]
  exact ⟨rfl,hg.sell he⟩

end Impact.Phase

