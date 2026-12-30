import Impact.Rank.Deficit
import Impact.Rank.Ledger

/-! Transport between the discrete matrix and its continuous tests. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap Gap.Panels

namespace MatrixData
variable {N : List Node} {L : List Site} {M : List Entry} (h : MatrixData N L M)
    {i j : Fin N.length} {t : ℝ}

theorem next (r : Run N) (hi : i.val+1=j.val) :
    (h.row i).site.z < (h.row j).site.z ∧ (h.row j).site.z ≤ T := by
  rw [←h.z_eq,←h.z_eq]
  exact ⟨(r.adj hi).lt,(r.bounds j).hi.trans (r.bounds j).top⟩

include h in
theorem mesh (r : Run N) : Mesh L := by
  let R := fun l v : Site => l.z < v.z ∧ v.z ≤ T
  haveI : Trans R R R := ⟨fun p q => ⟨lt_trans p.1 q.1,q.2⟩⟩
  suffices hc : List.IsChain R L from hc.pairwise
  rw [List.isChain_iff_getElem]
  intro n hn
  have he := h.len
  have ha := h.next r (i:=⟨n,by omega⟩) (j:=⟨n+1,by omega⟩) rfl
  rw [h.local_site,h.local_site] at ha
  exact ha

theorem between (r : Run N) (hi : i.val+1=j.val) (ht : t ∈ Ioc (N.get i).tick (N.get j).tick) :
    Window (h.row i).site.z (h.row j).site.z t := by
  have hp := h.next r hi
  rw [←h.z_eq,←h.z_eq] at hp ⊢
  exact ⟨hp.1,ht.1,ht.2,hp.2⟩

theorem shift (t : ℝ) (f : Site → ℝ) (i j : Fin N.length) :
    Panels.blend (N.get i) (N.get j) t
      (f (h.row i).site/fieldScale) (f (h.row j).site/fieldScale) =
    arc (h.row i).site.z (h.row j).site.z t (f (h.row i).site) (f (h.row j).site)/fieldScale := by
  rw [←h.z_eq,←h.z_eq]
  unfold Panels.blend arc Rank.blend west east wl wr Node.tick
  ring

end MatrixData
end Impact.Rank
