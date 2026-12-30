import Impact.Rank.Guard

/-! Two signed degree-eight inequalities for the far ends of a ray.
The change of variables used here is uniform in the radius. -/
namespace Impact.Rank
open Gap

structure Cap where
  bill : ℕ
  posL : ℕ
  posR : ℕ
  pos : ℕ
  negL : ℕ
  negR : ℕ
  neg : ℕ

structure Slope where
  dir : Dir
  shift : ℤ

def Slope.poly (s : Slope) (v : Site) (u : Cap) (i : ℤ) (g : ℕ) : Radial :=
  let h := (fieldScale:ℤ)
  let b := (2*(priceScale:ℤ)*(v.along s.dir).lower (-i))/(scale*h)
  let c := v.power.lower (i*s.shift)/h
  ⟨0,0,0,0,0,u.bill,0,b,c,g⟩

def Slope.check (s : Slope) (v : Site) (p : Guard) (u : Cap) :=
  let f := s.poly v u 1 p.g
  let g := s.poly v u (-1) p.g
  f.cover 0 1 1 10 64 u.posL && f.cover 5 8 1 0 64 u.posR &&
  (s.poly v u 1 p.big).full u.pos &&
  g.cover 0 1 1 10 64 u.negL && g.cover 5 8 1 0 64 u.negR &&
  (s.poly v u (-1) p.big).full u.neg

noncomputable section

def Apart (x : ℝ) := x ≤ 1/10 ∨ 5/8 ≤ x

def Slope.mu (s : Slope) := (s.shift:ℝ)/priceScale
def Slope.cert (s : Slope) (v : Site) (u : Cap) (n : ℕ) (range : ℝ → Prop) :=
  ∀ i : ℤ, Sign i → ∀ x : ℝ, 0 ≤ x → range x → 0 ≤ (s.poly v u i n).val x 0

variable {v w : Site} {s : Slope} {u y : Cap} {p q : Guard}
    {a b h c : ℝ} {m n : ℕ} {range : ℝ → Prop}

theorem Slope.general (ht : s.check v p u = true) :
    s.cert v u p.big (fun _ => True) := by
  simp only [check,Bool.and_eq_true] at ht
  rintro i (rfl|rfl) x hx _
  · exact Radial.full_ok ht.1.1.1.2 hx 0 le_rfl
  exact Radial.full_ok ht.2 hx 0 le_rfl

theorem Slope.partial_ok (ht : s.check v p u = true) : s.cert v u p.g Apart := by
  simp only [check,Bool.and_eq_true] at ht
  have he (i : ℤ) : 0 ≤ (s.poly v u i p.g).d := le_rfl
  rintro i (rfl|rfl) x hx (h|h)
  · exact Radial.cover_ok (he _) (by simpa) (by norm_num;linarith) ht.1.1.1.1.1 0 le_rfl
  · exact Radial.cover_ok (he _) (by norm_num;linarith) (by simp) ht.1.1.1.1.2 0 le_rfl
  · exact Radial.cover_ok (he _) (by simpa) (by norm_num;linarith) ht.1.1.2 0 le_rfl
  exact Radial.cover_ok (he _) (by norm_num;linarith) (by simp) ht.1.2 0 le_rfl

theorem Slope.average (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : Fits a b (v.along s.dir) (w.along s.dir) (scale*fieldScale*h))
    (hp : Fits a b v.power w.power (fieldScale*c))
    (hu : s.cert v u m range) (hy : s.cert w y n range) (x : ℝ) (hx : range |x|) :
    2*h*eta x ≤ mix a b m n * x^8 + s.mu*c*x^5 + mix a b u.bill y.bill := by
  obtain ⟨i,hi,he⟩ := choose_sign x
  have h7 : blend a b (s.poly v u i m).c4 (s.poly w y i n).c4 ≤
      -(i:ℝ)*priceScale*2*h := by
    unfold poly
    apply div_down ha hb _ _ _ (by decide)
    have hh := hd (-i)
    unfold blend at *
    push_cast at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2*priceScale by positivity)]
  have h9 : blend a b (s.poly v u i m).c5 (s.poly w y i n).c5 ≤ (i:ℝ)*s.shift*c := by
    unfold poly
    apply div_down ha hb _ _ _ (by decide)
    have hh := hp (i*s.shift)
    push_cast at hh ⊢
    linarith only [hh]
  have hg := blend_mono ha hb (hu i hi |x| (abs_nonneg _) hx) (hy i hi |x| (abs_nonneg _) hx)
  rw [mixed_eval] at hg
  have hu7 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ |x|^4 by positivity)
  have hu9 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ |x|^5 by positivity)
  have hy7 : eta x = i*|x|^4 := by
    calc
      eta x = eta (i*|x|) := by rw [←he]
      _ = _ := by rcases hi with rfl|rfl <;> norm_num [eta] <;> ring
  have hy9 : x^5 = i*|x|^5 := by
    calc
      x^5 = (i*|x|)^5 := by rw [←he]
      _ = _ := by rcases hi with rfl|rfl <;> norm_num;ring
  have hy14 : x^8 = |x|^8 := by rw [show 8=2*4 from rfl,pow_mul,pow_mul,sq_abs]
  rw [hy7,hy9,hy14]
  simp only [zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hg
  simp only [poly,Int.cast_natCast,Int.cast_zero,blend] at hu7 hu9 hg
  unfold mix mu blend
  norm_num [priceScale] at hu7 hu9 hg ⊢
  linarith only [hu7,hu9,hg]

end
end Impact.Rank
