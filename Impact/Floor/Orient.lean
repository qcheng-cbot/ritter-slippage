import Impact.Floor.Charge
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix}
def reverseMix (u : Mix) : Mix := ⟨u.sell,u.buy,by rw [add_comm];exact u.space⟩

theorem rev_x (u : Mix) : (reverseMix u).x = -u.x := by unfold Mix.x reverseMix;dsimp;ring
theorem rev_z (u : Mix) : (reverseMix u).z = -u.z := by unfold Mix.z reverseMix;dsimp;ring
theorem rev_a (u : Mix) : (reverseMix u).a = u.a := add_comm _ _
theorem rev_b (u : Mix) : (reverseMix u).b = u.b := add_comm _ _
theorem rev_cost (u : Mix) : (reverseMix u).cost = u.cost := by rw [Mix.cost,rev_a,rev_b];rfl

theorem Champion.rev {p : Grid (Fin n)} (hw : Champion p s w) :
    Champion p s (reverseMix ∘ w) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,hw.safe,hw.low,hw.high⟩
  · simpa only [Tiles.Balanced,Function.comp_apply,rev_x,mul_neg,Finset.sum_neg_distrib,
      neg_eq_zero] using (show p.Balanced w from hw.bal)
  · simpa only [Tiles.A,Tiles.B,Function.comp_apply,rev_a,rev_b] using hw.norm
  · simpa only [Tiles.B,Function.comp_apply,rev_b] using hw.size
  · simpa only [Tiles.B,Function.comp_apply,rev_b] using hw.cap
  · simpa only [Tiles.J,Tiles.mat,Tiles.D,Function.comp_apply,rev_x,rev_z,rev_cost,
      mul_neg,neg_mul,neg_neg] using hw.zero

theorem Station.rev (hw : Station h s g L w) :
    Station h s g (-L) (reverseMix ∘ w) := by
  refine ⟨hw.step,hw.champ.rev,hw.lo,hw.hi,?_⟩
  intro i r
  have he := hw.min i (-r)
  simp only [price,Function.comp_apply,rev_x,rev_z,rev_cost,H,Y,Q,lead,lag,readX,readZ,
    mul_neg,neg_mul,Finset.sum_neg_distrib,abs_neg] at he ⊢
  linarith only [he]

theorem oriented (hn : Step (n+1) h) (he : s=Ritter.grid_threshold (n+1) hn.nat)
    (hk : 0 < n) (hs : threshold - s ≤ h/1000) :
    ∃ g L, ∃ w : Fin (n+1) → Mix, Station h s g L w ∧ 1/10^20 ≤ readX w (Fin.last n) := by
  obtain ⟨a,b,v,hv⟩ := stationary hn he (by linarith only [hs,hn.le,Illustration.lower])
  have hx := packet hv hk hs
  rcases le_total 0 (readX v (Fin.last n)) with hp|hp
  · rw [abs_of_nonneg hp] at hx
    exact ⟨a,b,v,hv,hx⟩
  rw [abs_of_nonpos hp] at hx
  refine ⟨a,-b,_,hv.rev,?_⟩
  rwa [readX,Function.comp_apply,rev_x]

end Impact.Floor
