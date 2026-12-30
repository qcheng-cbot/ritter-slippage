import Impact.Mesh.Correlations
/-! Project a bounded field onto the full lattice. Freezing its primitive
off the trading day extends the field by zero, including at partial cells. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Mesh
open Relax Strict Phase Choice
variable {x z : ℝ → ℝ} {n : ℕ} {a b h : ℝ} {i : ℤ}

def stop (t : ℝ) := max 0 (min 1 t)
def flow (x : ℝ → ℝ) (t : ℝ) := stock x (stop t)
def node (h a : ℝ) (i : ℤ) := i*h-a

def sample (x : ℝ → ℝ) (h a : ℝ) (i : ℤ) :=
  (flow x (node h a (i+1)) - flow x (node h a i)) / h

def project (x z : ℝ → ℝ) (h a : ℝ) := bill h (sample x h a) (sample z h a)

theorem stop_in (ha : 0 ≤ a) (hb : a ≤ 1) : stop a = a := by
  rw [stop,min_eq_right hb,max_eq_right ha]

theorem stop_shift (hab : a ≤ b) : stop a ≤ stop b ∧ stop b - stop a ≤ b - a := by
  unfold stop
  constructor
  · gcongr
  · rcases le_total b 0 with hb|hb
    · rw [max_eq_left ((min_le_right _ _).trans hb)]
      linarith [le_max_left 0 (min (1:ℝ) a)]
    rcases le_total 1 a with ha|ha
    · rw [min_eq_left ha,min_eq_left (ha.trans hab),sub_self]
      exact sub_nonneg.mpr hab
    rw [min_eq_right ha,max_eq_right (le_min zero_le_one hb)]
    linarith [min_le_right (1:ℝ) b,le_max_right (0:ℝ) a]

theorem field_mass (hx : Field 1200 x) (hab : a ≤ b) :
    |stock x b - stock x a| ≤ 1200*(b-a) := by
  rw [← Nice.stock_delta ⟨_,hx⟩ hab]
  apply abs_integral_le_integral_abs.trans
  have hi : IntegrableOn x (Ioc a b) := (Nice.ii ⟨_,hx⟩ a b).1
  have hc : IntegrableOn (fun _ => (1200:ℝ)) (Ioc a b) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have he := setIntegral_mono_on hi.abs hc measurableSet_Ioc (fun t _ => hx.bound t)
  refine he.trans ?_
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,mul_comm]

theorem flow_lip (hx : Field 1200 x) (hab : a ≤ b) :
    |flow x b - flow x a| ≤ 1200*(b-a) :=
  (field_mass hx (stop_shift hab).1).trans (mul_le_mul_of_nonneg_left (stop_shift hab).2 (by norm_num))

theorem node_add (h a : ℝ) (i : ℤ) : node h a (i+1) = node h a i + h := by
  simp only [node,Int.cast_add,Int.cast_one]
  ring

theorem sample_bound (hx : Field 1200 x) (hh : 0 < h) (a : ℝ) (i : ℤ) :
    |sample x h a i| ≤ 1200 := by
  unfold sample
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,node_add]
  have he := flow_lip hx (show node h a i ≤ node h a i+h by linarith)
  rwa [add_sub_cancel_left] at he

theorem sample_packed (x : ℝ → ℝ) (hn : Step n h) (ha : 0 ≤ a) (hb : a ≤ h) :
    Packed n (sample x h a) := by
  intro i hi
  rw [sample,node_add,flow,flow]
  have hh := hn.pos
  rcases hi with hi|hi
  · have hl : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    have hz : node h a i + h ≤ 0 := by unfold node;linarith only [mul_le_mul_of_nonneg_right hl hh.le,ha]
    rw [stop,stop,max_eq_left ((min_le_right _ _).trans hz),
      max_eq_left ((min_le_right _ _).trans (show node h a i ≤ 0 by linarith)),sub_self,zero_div]
  · have hl : (n:ℝ)+1 ≤ i := by exact_mod_cast (show (n:ℤ)+1 ≤ i by omega)
    have hz : 1 ≤ node h a i := by unfold node;linarith only [mul_le_mul_of_nonneg_right hl hh.le,hb,hn.eq]
    rw [stop,stop,min_eq_left (show 1 ≤ node h a i+h by linarith),min_eq_left hz,sub_self,zero_div]

theorem sample_pair (x : ℝ → ℝ) (h a : ℝ) (k : ℤ) :
    sample x (2*h) (a-k*h) = pair (sample x h a) k := by
  funext i
  have h1 : node (2*h) (a-k*h) i = node h a (2*i+k) := by unfold node;push_cast;ring
  have h2 : node (2*h) (a-k*h) (i+1) = node h a (2*i+k+1+1) := by unfold node;push_cast;ring
  unfold pair sample
  rw [h1,h2,div_mul_eq_div_div_swap]
  ring

theorem sample_on (hx : Field 1200 x) {c : Cell}
    (hl : c.a = stop (node h a i)) (hr : c.b = stop (node h a (i+1)))
    (h0 : 0 < h) : c.mass x = h * sample x h a i := by
  rw [Cell.mass,Cell.dom,Nice.stock_delta ⟨_,hx⟩ c.lt.le,hl,hr,sample,flow,flow,
    mul_div_cancel₀ _ h0.ne']

end Impact.Mesh
