import Impact.Rank.Local

/-! Uniform lower bounds for the transaction density. A second bound applies
below 1/2 and above 5 in the absolute third root of the shifted signal. -/
namespace Impact.Rank

def blank (T : ℕ) (d : Dir := ⟨0,0,0⟩) : Ticket := ⟨d,0,0,[],0,0,T⟩

def Radial.drop (f : Radial) (n : ℕ) : Radial :=
  { f with c8 := f.c8 - n }

structure Guard where
  g : ℕ
  plus : ℕ
  minus : ℕ
  big : ℕ
  plusL : ℕ
  plusR : ℕ
  minusL : ℕ
  minusR : ℕ

def Guard.check (T : ℕ) (v : Site) (p : Guard) : Bool :=
  let P := (blank T).build v 0 1 1
  let Q := (blank T).build v 0 1 (-1)
  (P.drop p.g).full p.plus && (Q.drop p.g).full p.minus &&
    (P.drop p.big).cover 0 1 1 2 64 p.plusL &&
    (P.drop p.big).cover 5 1 1 0 64 p.plusR &&
    (Q.drop p.big).cover 0 1 1 2 64 p.minusL &&
    (Q.drop p.big).cover 5 1 1 0 64 p.minusR

noncomputable section

def Far (x : ℝ) := x ≤ 1/2 ∨ 5 ≤ x

variable {v w : Site} {T : ℕ} {p q : Guard} {x z : ℝ}

def Guard.Safe (T : ℕ) (v : Site) (n : ℕ) (range : ℝ → Prop) : Prop :=
  ∀ (d : Dir) (i j : ℤ), Sign i → Sign j → ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → range x →
    (n:ℝ)*x^8 ≤ ((blank T d).build v 0 i j).val x z

theorem Radial.drop_ok {f : Radial} {n : ℕ}
    (h : 0 ≤ (f.drop n).val x z) : (n:ℝ)*x^8 ≤ f.val x z := by
  simp only [drop,val,A,B,C,Int.cast_sub,Int.cast_natCast] at h ⊢
  linarith only [h]

theorem blank_eq (T : ℕ) (v : Site) (d : Dir) (i j : ℤ) :
    (blank T d).build v 0 i j = (blank T).build v 0 1 (i*j) := by
  simp [blank,Ticket.build,weighted,Rail.zero,Rail.lower]

theorem Sign.times {i j : ℤ} (hi : Sign i) (hj : Sign j) : Sign (i*j) := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> norm_num [Sign]

theorem Guard.small (hp : check T v p = true) : Safe T v p.g (fun _ => True) := by
  simp only [check,Bool.and_eq_true] at hp
  intro d i j hi hj x z hx hz _
  rw [blank_eq]
  apply Radial.drop_ok
  rcases hi.times hj with h|h <;> rw [h]
  · exact Radial.full_ok hp.1.1.1.1.1 hx z hz
  exact Radial.full_ok hp.1.1.1.1.2 hx z hz

theorem Radial.far_ok {f : Radial} {a b c n : ℕ}
    (h0 : (f.drop a).full b = true)
    (hl : (f.drop n).cover 0 1 1 2 64 c = true)
    {e : ℕ} (hr : (f.drop n).cover 5 1 1 0 64 e = true)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (h : Far x) :
    (n:ℝ)*x^8 ≤ f.val x z := by
  have hd : 0 ≤ (f.drop n).d := of_decide_eq_true (Bool.and_eq_true_iff.mp h0).1
  apply drop_ok
  rcases h with h|h
  · exact cover_ok hd (by simpa) (by norm_num;linarith) hl z hz
  exact cover_ok hd (by simpa) (by simp) hr z hz

theorem Guard.large (hp : check T v p = true) : Safe T v p.big Far := by
  simp only [check,Bool.and_eq_true] at hp
  intro d i j hi hj x z hx hz h
  rw [blank_eq]
  rcases hi.times hj with ht|ht <;> rw [ht]
  · exact Radial.far_ok hp.1.1.1.1.1 hp.1.1.1.2 hp.1.1.2 hx hz h
  exact Radial.far_ok hp.1.1.1.1.2 hp.1.2 hp.2 hx hz h

def blankPay : Pay := ⟨0,0,0,0,0⟩

def mix (a b : ℝ) (p q : ℕ) := (1:ℝ)/priceScale*blend a b p q

theorem Bounds.lower {a b W c d h : ℝ} {dir : Dir} {i j : ℕ} {range : ℝ → Prop}
    (hb : Bounds a b v w (blank T dir) W c d h 0 0)
    (hp : Guard.Safe T v i range) (hq : Guard.Safe T w j range)
    (u z : ℝ) (hr : range |u|) :
    mix a b i j * u^8 ≤ atom T W c d u z := by
  have hx := hb.local_ge (p:=blankPay) (q:=blankPay) (P:=i) (Q:=j) (range:=range)
    (hp dir) (hq dir) u z hr
  simpa [mix,localTerm,blankPay,Pay.fee,blank,Ticket.L,Ticket.mu,blend] using hx

end
end Impact.Rank
