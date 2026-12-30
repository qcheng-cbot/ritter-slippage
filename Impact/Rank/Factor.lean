import Impact.Rank.Matrix

/-! Check the factor of the corrected graph. The reindexing identifies
each matrix row with a knot of the old quadrature and of the new one. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap Gap.Panels

namespace MatrixData
variable {N : List Node} {L : List Site} {M : List Entry}

theorem sizes (h : MatrixData N L M) : M.length=N.length ∧ M.length=L.length :=
  ⟨by rw [←h.nodes,List.length_map],by rw [←h.sites,List.length_map]⟩

theorem len (h : MatrixData N L M) : N.length=L.length := h.sizes.1.symm.trans h.sizes.2

def row (h : MatrixData N L M) (i : Fin N.length) : Entry := M.get ⟨i.val,by
  rw [h.sizes.1];exact i.isLt⟩

theorem orig (h : MatrixData N L M) (i : Fin N.length) :
    (h.row i).node = N.get i := by
  have he := h.nodes
  subst N
  simp [row]

theorem local_site (h : MatrixData N L M) (i : Fin N.length) :
    (h.row i).site = L[i.val]'(h.len ▸ i.isLt) := by
  have he := h.sites
  subst L
  simp [row]

theorem mem (h : MatrixData N L M) (i : Fin N.length) : h.row i ∈ M := M.get_mem _

theorem checked (h : MatrixData N L M) (i : Fin N.length) :
    Entry.pass N M (h.row i) = true := h.passes _ (h.mem i)

theorem z_eq (h : MatrixData N L M) (i : Fin N.length) :
    (N.get i).z = (h.row i).site.z := by
  have hh := h.checked i
  simp only [Entry.pass,Bool.and_eq_true,beq_iff_eq,h.orig] at hh
  exact hh.1.1.2

def a (h : MatrixData N L M) (i : Fin N.length) := ((h.row i).site.r1 : ℝ)/fieldScale
def b (h : MatrixData N L M) (i : Fin N.length) := ((h.row i).site.r2 : ℝ)/fieldScale
def fee (h : MatrixData N L M) (i : Fin N.length) := ((h.row i).site.fee : ℝ)/fieldScale
def diag (h : MatrixData N L M) (i : Fin N.length) := ((h.row i).diag : ℝ)/J

def k (h : MatrixData N L M) (i j : Fin N.length) := tilt (h.row i) (h.row j)

def table (h : MatrixData N L M) :=
  adjusted (fun i j : Fin N.length => (link (N.get i) (N.get j):ℝ) * h.k i j)
    (fun i => ((h.row i).site.r1:ℝ)) (fun i => ((h.row i).site.r2:ℝ))

theorem triangle (h : MatrixData N L M) (r : Run N)
    (i j : Fin N.length) (hi : j ≤ i) :
    |(biasK:ℝ) - Edges h.table i j +
      (if i=j then ((h.row i).diag:ℝ)-N.length*err else 0) -
      Gram.inner (Entry.factor N.length (h.row i)) (Entry.factor N.length (h.row j))| ≤ (err:ℝ) := by
  have hx := h.checked i
  have hy := h.checked j
  simp only [Entry.pass,Bool.and_eq_true,List.all_eq_true] at hx hy
  have hh := hx.1.2 _ (h.mem j)
  have ht : (h.row j).node.i ≤ (h.row i).node.i := by
    rw [h.orig,h.orig,index r.chain,index r.chain];exact hi
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr ht,false_or] at hh
  have he := close_pair hx.1.1.1 hy.1.1.1 hh
  rw [table,adjusted_edges]
  simpa only [k,Edges,Nat.cast_add,h.orig,index r.chain,Fin.val_inj] using he

theorem psd (h : MatrixData N L M) (r : Run N) :
    Positive h.diag (adjusted (Cone.tiltedC (rowC N) h.k) h.a h.b) 0 := by
  have hp : Positive (fun i => ((h.row i).diag:ℝ)) h.table biasK := by
    apply Gram.accept (fun i => Entry.factor N.length (h.row i)) (Nat.cast_nonneg err)
    intro i j
    rw [Fintype.card_fin]
    rcases le_or_gt j i with h'|h'
    · exact h.triangle r i j h'
    have hh := h.triangle r j i h'.le
    simp only [Edges,if_neg h'.ne,if_neg h'.ne',Gram.inner] at hh ⊢
    rw [add_comm (h.table i j)]
    simp_rw [mul_comm (Entry.factor N.length (h.row i) _) _]
    exact hh
  have hh : adjusted (Cone.tiltedC (rowC N) h.k) h.a h.b = fun i j => h.table i j / J := by
    ext i j
    unfold table adjusted Cone.tiltedC rowC a b
    norm_num [fieldScale,J]
    ring
  rw [hh,show (0:ℝ) = (biasK:ℝ)/J by norm_num [biasK,J]]
  exact Gram.rescale hp Jpos

end MatrixData
end Impact.Rank

