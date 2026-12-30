import Impact.Rank.Basis

/-! From the adjoint polynomial checks to simultaneous interpolated
bounds for two time-dependent test functions. -/
noncomputable section
namespace Impact.Rank
open Gap Gap.Panels Packed

variable {k l r : ℕ} {u v t s : ℝ} {z y : Packed}

theorem shape_okay (hw : Window l r t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < s)
    (hz : Holds k u v 1 z (s*r4 t)) (hy : Holds k u v 1 y s)
    {e d : ℕ} {q : List ℤ} {L R : Rail} (hd : 0 < d)
    (ht : shapeTests l r k e d z y q L R = true) :
    Fits (west l r t) (east l r t) L R (fieldScale*part q e d t) := by
  have hn := hz.pow 4
  rw [mul_pow,r4_pow t hw.inside.2] at hn
  have ha := hy.pow 4
  have hp := (((ha.pow q.length).mul (hy.pow e)).sc d)
  have hb := (((series_ok hn ha q).mul ha).mul (hz.pow e)).sc
    (fieldScale*((r:ℤ)^4-(l:ℤ)^4))
  simp only [Nat.one_mul] at hp hb
  rw [show 4*q.length+4+e=4+(4*q.length+e) by omega] at hb
  have hh := fence_ok hu hv ((runback_ok hw hn ha L.lo R.lo).mul hp) hb
    ((runback_ok hw hn ha L.hi R.hi).mul hp) ht
  push_cast at hh
  have hl := hw.span_pos
  let M := span l r*s^4*(d*((s^4)^q.length*s^e))
  have hm : 0 < M := by unfold M;positivity
  have he : M*(fieldScale*part q e d t) =
      (fieldScale:ℝ)*((r:ℝ)^4-(l:ℝ)^4) *
        (((s^4)^q.length*poly q (1-t))*s^4*(s*r4 t)^e) := by
    unfold M span part
    have hd' : (0:ℝ)<d := by exact_mod_cast hd
    field_simp
    rw [mul_pow]
    ring
  rw [fits_iff]
  unfold arc at hh
  constructor
  · apply le_of_mul_le_mul_left _ hm
    rw [he]
    unfold M
    linarith only [hh.1]
  apply le_of_mul_le_mul_left _ hm
  rw [he]
  unfold M
  linarith only [hh.2]

def Enclosed (a b t m : ℝ) : List Basis → List Duo → List Duo → Prop
  | [],[],[] => True
  | q::qs, l::ls, r::rs =>
    Fits a b l.1 r.1 (fieldScale*(m*q.F t)) ∧ Fits a b l.2 r.2 (fieldScale*(m*q.G t)) ∧
      Enclosed a b t m qs ls rs
  | _,_,_ => False

theorem shapeList_ok (hw : Window l r t) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < s)
    (hz : Holds k u v 1 z (s*r4 t)) (hy : Holds k u v 1 y s)
    {Q : List Basis} {L R : List Duo} (hd : ∀ q ∈ Q, 0 < q.den)
    (ht : shapeList l r k z y Q L R = true) :
    Enclosed (west l r t) (east l r t) t 1 Q L R := by
  induction Q generalizing L R with
  | nil => cases L <;> cases R <;> simp_all [shapeList,Enclosed]
  | cons q qs ih =>
    cases L with
    | nil => simp [shapeList] at ht
    | cons f fs =>
      cases R with
      | nil => simp [shapeList] at ht
      | cons g gs =>
        simp only [shapeList,basisTest,Bool.and_eq_true] at ht
        rw [Enclosed]
        simp only [one_mul]
        have hh := hd q List.mem_cons_self
        exact ⟨shape_okay hw hu hv hs hz hy hh ht.1.1,
          shape_okay hw hu hv hs hz hy hh ht.1.2,ih (fun q h => hd q (List.mem_cons_of_mem _ h)) ht.2⟩

theorem pass_ok {L R : Site} (hw : Window L.z R.z t) {Q : List Basis} {d : Gate}
    (hd : ∀ q ∈ Q, 0 < q.den) (ht : pass Q L R d = true) :
    Enclosed (west L.z R.z t) (east L.z R.z t) t 1 Q L.entry R.entry := by
  simp only [pass,Bool.and_eq_true] at ht
  obtain ⟨h,h1,h2⟩ := gate_range hw ht.1
  obtain ⟨u,v,hu,hv,hw',hz⟩ := coordinates 3730 h h1 h2
  have hy := hw'.sc grid
  rw [mul_one,Int.cast_natCast] at hy
  exact shapeList_ok hw hu hv grid_pos hz hy hd ht.2

def lin (m : Basis → ℝ → ℝ) : List ℤ → List Basis → ℝ → ℝ
  | i::is, q::qs, t => (i:ℝ)/priceScale*m q t+lin m is qs t
  | _,_,_ => 0

theorem Enclosed.pair {a b m : ℝ} {Q : List Basis} {L R : List Duo}
    (he : Enclosed a b t m Q L R) (vs : List ℤ) :
    Fits a b (weighted vs L).1 (weighted vs R).1
      (priceScale*fieldScale*(m*lin Basis.F vs Q t)) ∧
    Fits a b (weighted vs L).2 (weighted vs R).2
      (priceScale*fieldScale*(m*lin Basis.G vs Q t)) := by
  induction vs generalizing Q L R with
  | nil => simp [lin,weighted,Fits.zero]
  | cons i is ih =>
    cases Q with
    | nil => cases L <;> cases R <;> simp_all [lin,weighted,Fits.zero,Enclosed]
    | cons q qs =>
      cases L with
      | nil => simp [Enclosed] at he
      | cons f fs =>
        cases R with
        | nil => simp [Enclosed] at he
        | cons g gs =>
          rw [Enclosed] at he
          obtain ⟨h1,h2⟩ := ih he.2.2
          have hp : (priceScale:ℝ) ≠ 0 := by norm_num [priceScale]
          rw [weighted,weighted,lin,lin]
          constructor
          · convert (he.1.mul i).add h1 using 1
            field_simp
          convert (he.2.1.mul i).add h2 using 1
          field_simp

end Impact.Rank
