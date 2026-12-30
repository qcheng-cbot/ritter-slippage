import Impact.Floor.Coordinates
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
namespace Box
open Set
variable {n : ℕ} {h : ℝ} {p : Grid (Fin n)}
def X (y : Chart n) (i : Fin n) := amt (y i).1 - amt (y i).2
def Z (y : Chart n) (i : Fin n) := rt (y i).1 - rt (y i).2
def V (p : Grid (Fin n)) (y : Chart n) := ∑ i, (p.cell i).len * X y i
def A (p : Grid (Fin n)) (y : Chart n) :=
  ∑ i, (p.cell i).len * (bill (y i).1 + bill (y i).2)
def B (p : Grid (Fin n)) (y : Chart n) :=
  ∑ i, (p.cell i).len * (amt (y i).1 + amt (y i).2)
def cost (p : Grid (Fin n)) (s : ℝ) (y : Chart n) :=
  p.mat (X y) (Z y) + s * (A p y+B p y)
def topPoint (n : ℕ) : Chart n := fun _ =>
  (((n:ℝ)+1,(n:ℝ)+1),((n:ℝ)+1,(n:ℝ)+1))

def feasible (p : Grid (Fin n)) : Set (Chart n) :=
  Icc 0 (topPoint n) ∩ {y | (∀ i, used (y i) ≤ 1) ∧ V p y=0 ∧
    A p y=B p y ∧ 1/40000 ≤ B p y ∧ B p y ≤ 1}

theorem compact (p : Grid (Fin n)) : IsCompact (feasible p) := by
  have ha : Continuous (A p) := by unfold A bill;fun_prop
  have hb : Continuous (B p) := by unfold B amt;fun_prop
  have hv : Continuous (V p) := by unfold V X amt;fun_prop
  have hh : IsClosed {y : Chart n | ∀ i, used (y i) ≤ 1} := by
    rw [setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (show Continuous (fun y : Chart n => used (y i)) by unfold used; fun_prop)
        continuous_const
  exact isCompact_Icc.inter_right (hh.inter ((isClosed_eq hv continuous_const).inter
    ((isClosed_eq ha hb).inter ((isClosed_le continuous_const hb).inter
      (isClosed_le hb continuous_const)))))

theorem cost_cont (p : Grid (Fin n)) (s : ℝ) : Continuous (cost p s) := by
  unfold cost Tiles.mat X Z A B amt rt bill
  fun_prop

theorem encode (w : Fin n → Mix) : A p (enc w) = p.A w ∧ B p (enc w) = p.B w ∧
    X (enc w) = readX w ∧ Z (enc w) = readZ w := by
  simp only [A,B,enc,coord_p,coord_e,Tiles.A,Tiles.B,Mix.a,Mix.b,true_and]
  constructor <;> funext i
  · simp only [X,readX,Mix.x,enc,coord_p]
  · simp only [Z,readZ,Mix.z,enc,coord_q]

theorem encode_cost (w : Fin n → Mix) (s : ℝ) :
    cost p s (enc w)=p.J w+s*p.D w := by
  obtain ⟨ha,hb,hx,hz⟩ := encode (p:=p) w
  rw [cost,hx,hz,ha,hb,Tiles.D_eq]
  rfl

theorem encode_good (hn : Step n h) {w : Fin n → Mix}
    (hw : Trial (equal n hn.nat) w) :
    enc w ∈ feasible (equal n hn.nat) := by
  let p := equal n hn.nat
  have hh : ∀ i, 0 ≤ enc w i ∧ enc w i ≤ topPoint n i := by
    intro i
    have he : (p.cell i).len*(w i).a ≤ p.A w := Finset.single_le_sum
      (f:=fun j => (p.cell j).len*(w j).a)
      (fun j _ => mul_nonneg (p.cell j).pos.le (w j).an) (Finset.mem_univ i)
    have hu := he.trans (hw.norm.trans_le hw.cap)
    unfold p at hu
    rw [len hn] at hu
    have hm : (w i).a ≤ n := by
      apply le_of_mul_le_mul_right _ hn.pos
      rw [mul_comm,hn.eq]
      exact hu
    rw [Mix.a] at hm
    have hl := coord_range (n:=n) (w i).buy (w i).buy_le (by linarith [(w i).sell.en])
    have hr := coord_range (n:=n) (w i).sell (w i).sell_le (by linarith [(w i).buy.en])
    exact ⟨⟨hl.1,hr.1⟩,hl.2,hr.2⟩
  refine ⟨⟨fun i => (hh i).1,fun i => (hh i).2⟩,?_,?_,?_,?_,?_⟩
  · intro i; simp only [used,enc,coord_d]; exact (w i).space
  · rw [V,(encode (p:=p) w).2.2.1]
    exact hw.bal
  · rw [(encode w).1,(encode w).2.1];exact hw.norm
  · rw [(encode w).2.1]; exact hw.size
  · rw [(encode w).2.1]; exact hw.cap
end Box

end Impact.Floor
