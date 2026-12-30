import Impact.Rank.Book
import Impact.Gap.Nodes
/-! Exact integration in the transformed time coordinate. Each local
budget is rounded upwards by at most one unit in the finer scale. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap Gap.Panels

def Mesh (L : List Site) := List.Pairwise (fun l r => l.z < r.z ∧ r.z ≤ T) L

def piece (l r : Site) (x y : ℝ) := (Ioc (time l.z) (time r.z)).indicator
  (fun t => ell t * lineW l.z r.z t x y)

theorem piece_int (l r : Site) (x y : ℝ) : IntegrableOn (piece l r x y) unit.dom := by
  have hp : Continuous pow34 := Real.continuous_rpow_const (by norm_num)
  unfold piece
  apply IntegrableOn.indicator _ measurableSet_Ioc
  apply Strict.mul_on _ ell_int
  unfold lineW blend leftW rightW
  fun_prop

def area (l r x y : ℝ) :=
  (r-l)*((3*r^2+2*r*l+l^2)*x+(r^2+2*r*l+3*l^2)*y)/(T*(r^2+r*l+l^2))

theorem trapezoid {l r : Site} (h : l.z < r.z) (hr : r.z ≤ T) (x y : ℝ) :
    unit.mass (piece l r x y) = area l.z r.z x y := by
  let c : Cell := ⟨time l.z,time r.z,time_lt h⟩
  have hs : c.dom ⊆ unit.dom := fun _ ht =>
    ⟨lt_of_le_of_lt (time_nn l.z) ht.1,le_trans ht.2 (time_max hr)⟩
  let A := (x*(r.z:ℝ)^3-y*(l.z:ℝ)^3)/span3 l.z r.z
  let B := (y-x)*(T:ℝ)^3/span3 l.z r.z
  have he : unit.mass (piece l r x y) =
      c.mass (fun t => ell t*lineW l.z r.z t x y) := by
    unfold Cell.mass piece
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr
      (show Ioc (time l.z) (time r.z) ⊆ unit.dom from hs)]
    rfl
  have hp := span3_pos h
  have hh : c.mass (fun t => ell t*lineW l.z r.z t x y) =
      c.mass (fun t => A*ell t+B) := by
    apply c.mass_congr
    intro t ht
    have hw : Window l.z r.z t := ⟨h,ht.1,ht.2,hr⟩
    have hw' := hw.lineW_eq x y
    rw [cube_eq] at hw'
    unfold A B
    field_simp
    linear_combination (ell t)*hw' + (y-x)*(T:ℝ)^3*(pow34_mul hw.pos)
  have hv : c.mass (fun t => A*ell t+B) = c.mass (fun t => A*ell t)+c.mass (fun _ => B) :=
    integral_add ((ell_int.mono_set hs).const_mul A) (c.intg continuous_const)
  have hn := (monomial_total 0).mass c l.z r.z hs rfl rfl
  norm_num at hn
  rw [he,hh,hv,Cell.mass_mul,Cell.mass_const,hn]
  have hb : c.len = ((r.z:ℝ)/T)^4-((l.z:ℝ)/T)^4 := rfl
  rw [hb]
  have ht := Tpos
  have hr' : 0 < (r.z:ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h
  unfold A B area
  field_simp
  unfold span3
  ring

theorem code_le {l r : ℕ} (h : l < r) (x y : ℕ) :
    area l r ((1:ℝ)/priceScale*x) (1/priceScale*y) ≤
      (tot l r x y:ℝ)/(fieldScale*T*priceScale:ℝ) := by
  have hr := lt_of_le_of_lt (Nat.zero_le _) h
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hp : 0 < r^2+r*l+l^2 := by positivity
  have hc : (r-l)*((3*r^2+2*r*l+l^2)*x+(r^2+2*r*l+3*l^2)*y)*fieldScale <
      tot l r x y * (r^2+r*l+l^2) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have he := Nat.cast_lt (α:=ℝ) |>.mpr hc
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.le] at he
  push_cast at he
  have hf : 0 < (fieldScale:ℝ) := by norm_num [fieldScale]
  have hd : 0 < (priceScale:ℝ) := by norm_num [priceScale]
  have ht := Tpos
  unfold area
  field_simp
  linarith only [he]

variable {α : Type} {L : List Site} {R : List α}

def priceLine (f : α → ℝ) : List Site → List α → ℝ → ℝ
  | l::r::rs, i::j::js, t => piece l r (f i) (f j) t + priceLine f (r::rs) (j::js) t
  | _,_,_ => 0

theorem price_int (f : α → ℝ) (L : List Site) (R : List α) :
    IntegrableOn (priceLine f L R) unit.dom := by
  induction L, R using integralCode.induct with
  | case1 l r rs i j js ih => exact (piece_int _ _ _ _).add ih
  | case2 L R h =>
    have he : priceLine f L R = fun _ => 0 := by ext;unfold priceLine;split <;> grind
    rw [he];exact unit.intg continuous_const

theorem price_total (f : α → ℝ) (N : α → ℕ) (ha : ∀ i, f i = 1/priceScale*N i)
    (hm : Mesh L) (R : List α) :
    unit.mass (priceLine f L R) ≤ (integralCode N L R:ℝ)/(fieldScale*T*priceScale:ℝ) := by
  induction L, R using integralCode.induct with
  | case1 l r rs i j js ih =>
    have hp := List.pairwise_cons.mp hm
    have h := hp.1 r List.mem_cons_self
    have he : unit.mass (priceLine f (l::r::rs) (i::j::js)) =
        unit.mass (piece l r (f i) (f j)) + unit.mass (priceLine f (r::rs) (j::js)) :=
      integral_add (piece_int _ _ _ _) (price_int _ _ _)
    rw [he,trapezoid h.1 h.2,integralCode,ha,ha,Nat.cast_add,add_div]
    exact add_le_add (code_le h.1 _ _) (ih hp.2)
  | case2 L R h =>
    have he : priceLine f L R = fun _ => 0 := by ext;unfold priceLine;split <;> grind
    have hn : integralCode N L R = 0 := by unfold integralCode;split <;> grind
    rw [he,hn,Cell.mass_const];simp

theorem line_before {l : Site} (h : Mesh (l::L)) (f : α → ℝ) (R : List α) {t : ℝ}
    (ht : t ≤ time l.z) : priceLine f (l::L) R t = 0 := by
  induction L generalizing l R with
  | nil => cases R <;> simp [priceLine]
  | cons r rs ih =>
    cases R with
    | nil => simp [priceLine]
    | cons i is =>
      cases is with
      | nil => simp [priceLine]
      | cons j js =>
        have hp := List.pairwise_cons.mp h
        have hb : t ∉ Ioc (time l.z) (time r.z) := fun hx => ht.not_gt hx.1
        have hh := ht.trans (time_le (hp.1 r List.mem_cons_self).1.le)
        rw [priceLine,piece,indicator_of_notMem hb,ih hp.2 _ hh,add_zero]

theorem price_get (f : α → ℝ) {n : ℕ} (hm : Mesh L) (hl : L.length = R.length)
    (hi : n+1 < L.length) {t : ℝ} (ht : Window L[n].z L[n+1].z t) :
    priceLine f L R t = ell t * lineW L[n].z L[n+1].z t (f R[n]) (f R[n+1]) := by
  induction L, R using integralCode.induct generalizing n with
  | case1 l r rs i j js ih =>
    have hp := List.pairwise_cons.mp hm
    cases n with
    | zero =>
      have he : t ∈ Ioc (time l.z) (time r.z) := ⟨ht.start,ht.stop⟩
      rw [priceLine,piece,indicator_of_mem he,line_before hp.2 f _ ht.stop,add_zero]
      rfl
    | succ n =>
      simp only [List.getElem_cons_succ] at ht ⊢
      have hh : time r.z < t := by
        cases n with
        | zero => exact ht.start
        | succ n =>
          have hs := List.pairwise_cons.mp hp.2
          exact lt_trans (time_lt (hs.1 _ (List.getElem_mem _)).1) ht.start
      have ha : t ∉ Ioc (time l.z) (time r.z) := fun hu => hh.not_ge hu.2
      rw [priceLine,piece,indicator_of_notMem ha,zero_add]
      exact ih hp.2 (Nat.succ.inj hl) (Nat.lt_of_succ_lt_succ hi) ht
  | case2 L R h =>
    obtain _|⟨l,_|⟨r,rs⟩⟩ := L
    · simp at hi
    · simp at hi
    obtain _|⟨i,_|⟨j,js⟩⟩ := R
    · simp at hl
    · simp at hl
    exact False.elim (h l r rs i j js rfl rfl)

end Impact.Rank
