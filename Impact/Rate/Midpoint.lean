import Impact.Rate.Cross
/-! A midpoint test in the relaxed schedule class. The midpoint mixes
the two actions at each time and is feasible by the hull lemma. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def drive (v : ℝ → ℝ) (t : ℝ) := root (v t)
def excess (v : ℝ → ℝ) := impact v + threshold * expense v

variable {v u : ℝ → ℝ} {h c : ℝ}

theorem root_zero : root 0=0 := by simp [root]

theorem represent (hv : Nice v) (hb : unit.mass v=0) :
    ∃ p : Plan, p.x=v ∧ p.z=drive v ∧ p.vol=0 ∧ p.value=excess v := by
  obtain ⟨M,hv⟩ := hv
  have hs := ordinary_schedule hv hb
  have h : Book (Real.sqrt M) (ordinary v) := ⟨Real.sqrt_nonneg _,hs.buy,hs.sell⟩
  let p := Plan.ofBook h
  obtain ⟨hx,hz,ha,he,_⟩ := ordinary_fields v
  have h1 : p.x = v := hx
  have h2 : p.z = drive v := hz
  have h3 : p.fuel = expense v := by
    change unit.mass (fun t => square (ordinary v) t + volumeRate (ordinary v) t) = _
    rw [Nice.mass_add ⟨_,hs.a⟩ ⟨_,hs.b⟩,ha,he]
    rfl
  exact ⟨p,h1,h2,by rw [Plan.vol,h1,hb],
    by rw [Plan.value,Plan.harm,h1,h2,h3];rfl⟩

theorem midpoint (v u : Plan) (hv : v.vol=0) (hu : u.vol=0) :
    form unit unit (fun t => v.x t-u.x t) (fun t => v.z t-u.z t) ≤
    2*v.value + 2*u.value := by
  have h : Portion (1/2) (1/2) := ⟨by norm_num,by norm_num,by norm_num⟩
  have hh := (h.blend v u).safe (by rw [Plan.vol_blend,hv,hu];ring)
  simp only [Plan.value,Plan.harm_left,Plan.harm_right,Plan.fuel_blend] at hh
  unfold Plan.harm at hh
  rw [expand_sub v.nx u.nx v.nz u.nz]
  unfold Plan.value Plan.harm
  linarith only [hh]

theorem pure_midpoint (hv : Nice v) (hu : Nice u) (hb : unit.mass v=0) (hc : unit.mass u=0) :
    form unit unit (fun t => v t-u t) (fun t => drive v t-drive u t) ≤
    2*excess v + 2*excess u := by
  obtain ⟨p,hx,hz,h0,he⟩ := represent hv hb
  obtain ⟨q,hy,hw,h1,hf⟩ := represent hu hc
  simpa only [hx,hy,hz,hw,he,hf] using midpoint p q h0 h1

theorem hold_drive (hv : Held v) : Held (drive v) := by
  obtain ⟨M,hm⟩ := hv.nice
  refine ⟨⟨Real.sqrt M,root_cont.measurable.comp hm.meas,fun t => ?_⟩,
    fun t ht => by rw [drive,hv.off t ht,root_zero]⟩
  rw [←Real.sqrt_sq_eq_abs,drive,root_sq]
  exact Real.sqrt_le_sqrt (hm.bound t)

theorem root_bound (hv : Relax.Field 512 v) : Relax.Field 23 (drive v) := by
  refine ⟨root_cont.measurable.comp hv.meas,fun t => ?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,drive,root_sq]
  exact (hv.bound _).trans (by norm_num)

theorem insert_balanced (hv : Held v) (hb : unit.mass v=0) (hh : 0 ≤ h) (c : ℝ) :
    unit.mass (insertGap h c v) = 0 :=
  (mul_eq_zero.mp ((insert_mass hv hh c).trans hb)).resolve_left (by positivity)

theorem drive_insert (hh : 0 ≤ h) (c : ℝ) (v : ℝ → ℝ) :
    drive (insertGap h c v) = insertGap h c (drive v) :=
  insert_map hh c v root root_zero

end Impact.Rate

