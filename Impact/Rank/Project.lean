import Impact.Rank.Geometry
import Impact.Gap.Rectangles
/-! The integrable field projections are exactly the two algebraic
moments in the quadratic certificate. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap Gap.Panels

def projected (N : List Node) (c : Fin N.length → ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  ∑ i, c i*(density (N.get i) t * w x t)

variable {N : List Node} {L : List Site} {M : List Entry} {Y x : ℝ → ℝ}

theorem projected_int (r : Run N) (c : Fin N.length → ℝ) (hx : Continuous x) :
    IntegrableOn (projected N c x) unit.dom :=
  integrable_finset_sum _ fun i _ =>
    (Strict.mul_on unit (r.split.ig i) (w_cont hx)).const_mul (c i)

theorem projected_eq (r : Run N) (c : Fin N.length → ℝ) (hx : Continuous x) :
    unit.mass (projected N c x) = ∑ i, c i*U (density (N.get i)) x := by
  unfold projected U Cell.mass
  rw [integral_finset_sum _ (fun i _ =>
    (Strict.mul_on unit (r.split.ig i) (w_cont hx)).const_mul (c i))]
  simp only [integral_const_mul]

def spend (N : List Node) (c : Fin N.length → ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  ∑ i, c i*(density (N.get i) t * (w x t)^2)

theorem spend_int (r : Run N) (c : Fin N.length → ℝ) (hx : Continuous x) :
    IntegrableOn (spend N c x) unit.dom :=
  integrable_finset_sum _ fun i _ =>
    (Strict.mul_on unit (r.split.ig i) ((w_cont hx).pow 2)).const_mul (c i)

theorem spend_eq (r : Run N) (c : Fin N.length → ℝ) (hx : Continuous x) :
    unit.mass (spend N c x) = ∑ i, c i*V (density (N.get i)) x := by
  unfold spend V Cell.mass
  rw [integral_finset_sum _ (fun i _ =>
    (Strict.mul_on unit (r.split.ig i) ((w_cont hx).pow 2)).const_mul (c i))]
  simp only [integral_const_mul]

namespace MatrixData
variable (h : MatrixData N L M) {i j : Fin N.length} {t : ℝ}

theorem projected_panel (r : Run N) (s : Signal profile.p Y x)
    (hi : i.val+1=j.val) (he : t ∈ Ioc (N.get i).tick (N.get j).tick)
    (f : Site → ℝ) :
    projected N (fun k => f (h.row k).site / fieldScale) x t =
      ell t * pull t (arc (h.row i).site.z (h.row j).site.z t (f (h.row i).site)
        (f (h.row j).site)) * (eta (third (Y t))) := by
  unfold projected
  simp only [←mul_assoc,←Finset.sum_mul]
  rw [r.two hi he,h.shift t f,s.norm _ (h.between r hi he).inside,pow_third]
  unfold w rho pull
  rw [show profile.p = baseline from as_base,eta_mul (baseline_pos t (h.between r hi he).inside).le]
  ring

theorem spend_panel (r : Run N) (s : Signal profile.p Y x)
    (hi : i.val+1=j.val) (he : t ∈ Ioc (N.get i).tick (N.get j).tick) :
    spend N h.fee x t =
      ell t * level t (arc (h.row i).site.z (h.row j).site.z t
        (h.row i).site.fee (h.row j).site.fee) * (third (Y t))^8 := by
  unfold spend fee
  simp only [←mul_assoc,←Finset.sum_mul]
  have ht := (h.between r hi he).inside
  rw [r.two hi he,h.shift t (fun u => (u.fee:ℝ)),s.norm _ ht,pow_third]
  unfold w rho level
  rw [eta_sq]
  rw [show profile.p = baseline from as_base]
  have hp := baseline_pos t ht
  have hf : 0 < (fieldScale:ℝ) := by norm_num [fieldScale]
  field_simp

theorem fields (r : Run N) (s : Signal profile.p Y x) :
    Fields L Y (projected N h.a x) (projected N h.b x) (spend N h.fee x) := by
  refine ⟨h.mesh r,projected_int r _ s.cx,projected_int r _ s.cx,spend_int r _ s.cx,?_⟩
  intro t ht
  obtain ⟨i,j,hij,he⟩ := r.segment ht
  have ha : projected N h.a x t =
      ell t * pull t (arc (h.row i).site.z (h.row j).site.z t (h.row i).site.r1 (h.row j).site.r1) *
        (eta (third (Y t))) := h.projected_panel r s hij he (fun u => (u.r1:ℝ))
  have hb : projected N h.b x t =
      ell t * pull t (arc (h.row i).site.z (h.row j).site.z t (h.row i).site.r2 (h.row j).site.r2) *
        (eta (third (Y t))) := h.projected_panel r s hij he (fun u => (u.r2:ℝ))
  have hd := h.spend_panel r s hij he
  have hw := h.between r hij he
  rw [h.local_site,h.local_site] at ha hb hd hw
  refine ⟨i.val,by rw [hij,←h.len];exact j.isLt,?_⟩
  simpa only [hij] using And.intro hw (And.intro ha (And.intro hb hd))

theorem energy (r : Run N) (s : Signal profile.p Y x) {Z : ℝ → ℝ} (hy : Weak Y Z) :
    unit.mass (spend N h.fee x) ≤ 70*prodI Z (cent Y) +
      unit.mass (projected N h.a x)^2 + unit.mass (projected N h.b x)^2 := by
  rw [projected_eq r _ s.cx,projected_eq r _ s.cx,spend_eq r _ s.cx]
  have ha := s.potential profile.left.ig (flip_int profile.right.ig) r.split r.point
  have hb := Cone.charges (k:=h.k) s r.split r.edge
    (fun i j => div_nonneg (Nat.cast_nonneg _) Jpos.le)
    (fun i j => tilt_pos (h.row i) (h.row j)) hy profile.left profile.right
  have hd := h.graph r s
  simp only [newH,sub_mul,Finset.sum_sub_distrib] at hd
  linarith only [ha,hb,hd]

end MatrixData
end Impact.Rank

