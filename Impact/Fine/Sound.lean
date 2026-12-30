import Impact.Fine.Endpoint
/-!
Each cut supplied by the generator carries packed 60-bit approximations.
All checks use natural numbers. The proof allows arbitrary packed data.
-/
noncomputable section
namespace Impact.Fine
open Cert
def digits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => (x % 1152921504606846976) :: digits n (x / 1152921504606846976)

structure Node where
  c : Cut
  size : ℕ
  bits : List ℕ

def Node.test (s : Scale) (L : List Rate) (p : Node) : Bool :=
  decide (p.c.t ≤ s.T) && flow s p.c L ((p.bits.flatMap (digits 16)).take p.size) 0 0 0

theorem Node.valid {s : Scale} {L : List Rate} (hl : Cert.sequence s 0 L = true)
    {p : Node} (h : p.test s L = true) :
    |field s p.c.t L - p.c.value| ≤ p.c.e := by
  simp only [Node.test,Bool.and_eq_true,decide_eq_true_eq] at h
  simpa using (flow_valid s p.c L 0 0 0 0 _ hl h.1 h.2).2

def edge (s : Scale) (i : Rate) (x y : Cut) : Bool :=
  (i.l == x.t) && (i.r == y.t) &&
    decide (i.xp s * (y.a + x.b + x.e + y.e) + i.xm s * (x.a + y.b + x.e + y.e) + i.minus ≤
      i.plus + i.xp s * (x.a + y.b) + i.xm s * (y.a + x.b))

def rowOK (s : Scale) (L : List Rate) (i : Rate) : Prop :=
  (L.map (charge s i)).sum ≤ (i.plus:ℝ) - i.minus

theorem row_eq (s : Scale) (L : List Rate) (i : Rate) :
    (L.map (charge s i)).sum = (field s i.r L - field s i.l L)*i.X s := by
  induction L with
  | nil => simp [field]
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [charge,weight,field,List.map_cons,List.sum_cons]
    ring

theorem edge_valid {s : Scale} {L : List Rate} (hl : Cert.sequence s 0 L = true)
    {i : Rate} {x y : Node} (hx : x.test s L = true) (hy : y.test s L = true)
    (h : edge s i x.c y.c = true) : rowOK s L i := by
  simp only [edge,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp (Node.valid hl hx)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (Node.valid hl hy)
  have hl' : (field s y.c.t L - field s x.c.t L) * i.xp s ≤
      (y.c.value - x.c.value + x.c.e + y.c.e) * i.xp s :=
    mul_le_mul_of_nonneg_right (by linarith only [h₁,h₄]) (by positivity)
  have hu' : (field s x.c.t L - field s y.c.t L) * i.xm s ≤
      (x.c.value - y.c.value + x.c.e + y.c.e) * i.xm s :=
    mul_le_mul_of_nonneg_right (by linarith only [h₂,h₃]) (by positivity)
  have hc : (i.xp s:ℝ) * (y.c.a + (x.c.b:ℝ) + x.c.e + y.c.e) +
      i.xm s * (x.c.a + (y.c.b:ℝ) + x.c.e + y.c.e) + i.minus ≤
      i.plus + (i.xp s:ℝ) * (x.c.a + (y.c.b:ℝ)) + i.xm s * (y.c.a + (x.c.b:ℝ)) := by
    exact_mod_cast h.2
  unfold Cut.value at hl' hu'
  rw [rowOK,row_eq,h.1.1,h.1.2,Rate.X]
  linarith only [hc,hl',hu']

def chunk (s : Scale) (L : List Rate) : List Rate → List Node → Bool
  | [],[x] => x.test s L
  | i::is,x::y::ys => x.test s L && edge s i x.c y.c && chunk s L is (y::ys)
  | _,_ => false

theorem startOK {s : Scale} {L I : List Rate} {x : Node} {xs : List Node}
    (h : chunk s L I (x::xs) = true) : x.test s L = true := by
  cases I <;> cases xs <;> simp only [chunk,Bool.and_eq_true,Bool.false_eq_true] at h
  · exact h
  · exact h.1.1

def Good (s : Scale) (L I : List Rate) : Prop := ∀ i ∈ I, rowOK s L i

theorem chunk_valid {s : Scale} {L : List Rate} (hl : Cert.sequence s 0 L = true)
    (I : List Rate) (xs : List Node) (h : chunk s L I xs = true) : Good s L I := by
  induction I generalizing xs with
  | nil => simp [Good]
  | cons i is ih =>
    cases xs with
    | nil => simp [chunk] at h
    | cons x xs =>
      cases xs with
      | nil => simp [chunk] at h
      | cons y ys =>
        simp only [chunk,Bool.and_eq_true] at h
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hm
        · exact edge_valid hl h.1.1 (startOK h.2) h.1.2
        · exact ih _ h.2 j hm

theorem join {s : Scale} {L I J : List Rate} (h : Good s L I) (g : Good s L J) :
    Good s L (I ++ J) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (h i) (g i)

def total (s : Scale) (L : List Rate) (a b : ℕ) : Bool :=
  decide (0 < b) && ((L.map (fun i => i.pos s)).sum == (L.map (fun i => i.neg s)).sum) &&
    decide (b * s.T * s.R * (L.map Rate.plus).sum +
      a * s.H * s.M * (L.map (fun i => i.total s)).sum < b * s.T * s.R * (L.map Rate.minus).sum)

variable (s : Scale) (L : List Rate) (hl : Cert.sequence s 0 L = true)
include hl
theorem charge_bound (h : Good s L L) :
    (s.H:ℝ) * s.M^2 * s.R^3 * (grid s L hl).J (profile s L) ≤
      ((L.map Rate.plus).sum:ℝ) - (L.map Rate.minus).sum := by
  rw [Tiles.J,Tiles.mat,Finset.mul_sum,nsum,nsum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he := h _ (L.get_mem i)
  rw [rowOK,sum_list] at he
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) he
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [charge,profile]
  rw [← Rate.mix_X,← Rate.mix_Z,← width s L hl i j]
  ring

theorem valid (a b : ℕ) (h : total s L a b = true) (g : Good s L L) :
    (grid s L hl).Balanced (profile s L) ∧
      (grid s L hl).J (profile s L) + (a:ℝ)/b * (grid s L hl).D (profile s L) < 0 := by
  simp only [total,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hb : (0:ℝ) < b := by exact_mod_cast h.1.1
  have hh : (b:ℝ)*s.T*s.R * (L.map Rate.plus).sum +
      a*(s.H:ℝ)*s.M * (L.map (fun i => i.total s)).sum <
      b*(s.T:ℝ)*s.R * (L.map Rate.minus).sum := by exact_mod_cast h.2
  have hp := charge_bound s L hl g
  have hp' := mul_le_mul_of_nonneg_left hp (mul_pos (mul_pos hb s.Tpos) s.Rpos).le
  rw [← profile_cost s L hl] at hh
  refine ⟨profile_balanced s L hl h.1.2,?_⟩
  have hT := s.Tpos
  have hR := s.Rpos
  have hM := s.Mpos
  have hH := s.Hpos
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s.T:ℝ)*s.R^4*s.H*s.M^2*b by positivity)
  rw [mul_zero,mul_add]
  have H : (s.T:ℝ)*s.R^4*s.H*s.M^2*b * ((a:ℝ)/b * (grid s L hl).D (profile s L)) =
      a*(s.H:ℝ)*s.M * ((s.T:ℝ)*s.M*s.R^4 * (grid s L hl).D (profile s L)) := by
    field_simp
  rw [H]
  linarith only [hh,hp']

end Impact.Fine
