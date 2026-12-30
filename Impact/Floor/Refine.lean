import Impact.Floor.Count
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset Ritter
variable {n k : ℕ} {h s g L : ℝ} {w : Fin n → Mix}

def finer (hn : 0 < n) (hk : 0 < k) : Grid (Fin n × Fin k) :=
  let p := equal n hn
  p.bind (fun i => Tiles.uniform (p.cell i) k hk)

theorem substep (hn : Step n h) (hk : 0 < k) : Step (n*k) (h/k) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨Nat.mul_pos hn.nat hk,div_pos hn.pos hp,?_⟩
  rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hp.ne',hn.eq]

theorem identified (hn : 0 < n) (hk : 0 < k) (x : Fin n × Fin k) :
    (equal (n*k) (Nat.mul_pos hn hk)).cell (finProdFinEquiv x) = (finer hn hk).cell x := by
  have he := Step.of_nat hn
  rw [first_grid (substep he hk)]
  simp only [finer,Tiles.bind,Tiles.uniform,Tiles.chain,equal,unit,Cell.len,tile,node,
    finProdFinEquiv_apply_val]
  push_cast
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  congr 1 <;> field_simp <;> ring

theorem admissible (hn : 0 < n) (hk : 0 < k) (hs : GridSafe (n*k) (Nat.mul_pos hn hk) s)
    (v : Fin n × Fin k → Mix) (hv : (finer hn hk).Balanced v) :
    0 ≤ (finer hn hk).J v + s*(finer hn hk).D v := by
  let e : Fin n × Fin k ≃ Fin (n*k) := finProdFinEquiv
  let p := equal (n*k) (Nat.mul_pos hn hk)
  have he (i) : p.cell (e i) = (finer hn hk).cell i := identified hn hk i
  have hb : p.Balanced (v ∘ e.symm) := by
    unfold Tiles.Balanced
    rw [←Equiv.sum_comp e]
    simpa only [he,Function.comp_apply,Equiv.symm_apply_apply] using
      (show (∑ i, ((finer hn hk).cell i).len*(v i).x)=0 from hv)
  have ht := hs.2 _ hb
  change 0 ≤ p.J (v ∘ e.symm) + s*p.D (v ∘ e.symm) at ht
  have hD : p.D (v ∘ e.symm) = (finer hn hk).D v := by
    rw [Tiles.D,←Equiv.sum_comp e]
    simp only [he,Function.comp_apply,Equiv.symm_apply_apply,Tiles.D]
  have hJ : p.J (v ∘ e.symm) = (finer hn hk).J v := by
    rw [Tiles.J,Tiles.mat,←Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    rw [←Equiv.sum_comp e]
    simp only [he,Function.comp_apply,Equiv.symm_apply_apply]
  rwa [hD,hJ] at ht

theorem refine_mono (hn : 0 < n) (hk : 0 < k) :
    grid_threshold n hn ≤ grid_threshold (n*k) (Nat.mul_pos hn hk) := by
  have ht := (grid_cutoff (Nat.mul_pos hn hk) _).2 le_rfl
  refine (grid_cutoff hn _).1 ⟨ht.1,?_⟩
  intro w hw
  let p := equal n hn
  let q (i) := Tiles.uniform (p.cell i) k hk
  have hb : (finer hn hk).Balanced (fun x => w x.1) :=
    (p.sum_bind q (readX w)).trans hw
  have hJ : (finer hn hk).J (fun x => w x.1)=p.J w := p.mat_bind q (readX w) (readZ w)
  have hD : (finer hn hk).D (fun x => w x.1)=p.D w := p.sum_bind q (fun i => (w i).cost)
  have he := admissible hn hk ht _ hb
  rwa [hJ,hD] at he

end Impact.Floor
