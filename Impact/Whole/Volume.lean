import Impact.Whole.VolumeTest
/-! All calibrated schedules close to the best quotient obey a
volume restriction. This argument requires no attainment. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Choice Strict Relax

variable {m : ℝ → Mix} {M r : ℝ}

theorem square_le (hm : Schedule M m) :
    Strict.energy (X m) ≤ A m :=
  integral_mono (hm.x.power 2).ig hm.a.ig fun t => (m t).x_sq

theorem volume_sq (hm : Schedule M m) : (B m)^2 ≤ A m := by
  have h := squaring (X:=B m) (c:=unit) (u:=volumeRate m) ⟨_,hm.b⟩ Subset.rfl
    (by rw [unit_len,one_mul];rfl)
  rw [unit_len,one_mul] at h
  exact h.trans (integral_mono (hm.b.power 2).ig hm.a.ig fun t => (m t).b_sq)

theorem projected_X (hm : Schedule M m) (t : ℝ) :
    Clock.backward m t ^ 2 ≤ Real.sqrt (2/3) * A m :=
  (projected_bound ⟨_,hm.x⟩ hm.balanced (Clock.clip_mem t)).trans
    (mul_le_mul_of_nonneg_left (square_le hm) (Real.sqrt_nonneg _))

theorem Qnice (hm : Schedule M m) : Nice (Clock.backward m) := by
  refine ⟨Real.sqrt (Real.sqrt (2/3)*A m),(Clock.cb hm).measurable,fun t => ?_⟩
  rw [←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (projected_X hm t)

theorem Qeq (m : ℝ → Mix) : EqOn (Clock.backward m) (future (X m)) unit.dom := by
  intro t ht
  rw [Clock.backward,Clock.clip_eq (unit.sub ht)]

theorem total (hm : Schedule M m) (hp : ∀ t, Pass r |Clock.backward m t|) :
    B m ≤ r + 1.05*(A m-B m) + 6.35*(0.049*B m+I m) := by
  let q := Clock.backward m
  have hq := Qnice hm
  have hx : Nice (X m) := ⟨_,hm.x⟩
  have hz : Nice (Z m) := ⟨_,hm.z⟩
  have ha : Nice (square m) := ⟨_,hm.a⟩
  have hb : Nice (volumeRate m) := ⟨_,hm.b⟩
  have he := dissipation hx hq (Qeq m)
  have hi : I m = Gap.prodI (Z m) q := adjoint hx hz (Qeq m)
  let g (t : ℝ) := r + 1.05*((m t).a-(m t).b)
  let h (t : ℝ) := 0.049*(m t).b + (m t).z*q t
  let w (t : ℝ) := (1/2)*(q t)^2 + (-1)*((m t).x*q t)
  have ng : Nice g := (Nice.const _).add ((Nice.const _).mul (ha.sub hb))
  have nh : Nice h := ((Nice.const _).mul hb).add (hz.mul hq)
  have nw : Nice w := ((Nice.const _).mul (hq.power 2)).add ((Nice.const _).mul (hx.mul hq))
  have eg : unit.mass g = r+1.05*(A m-B m) := by
    change unit.mass (fun t => r + 1.05*(square m t-volumeRate m t)) = _
    rw [(Nice.const r).mass_add ((Nice.const _).mul (ha.sub hb)),Cell.mass_const,
      unit_len,one_mul,Cell.mass_mul]
    exact congrArg (fun v => r+1.05*v) (integral_sub ha.ig hb.ig)
  have eh : unit.mass h = 0.049*B m+I m := by
    rw [hi]
    exact (((Nice.const 0.049).mul hb).mass_add (hz.mul hq)).trans
      (by rw [Cell.mass_mul];rfl)
  have ew : unit.mass w = (1/2)*Strict.energy q + (-1)*Gap.prodI (X m) q :=
    (hq.power 2).masseq (hx.mul hq)
  have hk : B m ≤ unit.mass (fun t => g t + (6.35*h t+6.5*w t)) := by
    apply integral_mono hb.ig (ng.add (((Nice.const _).mul nh).add ((Nice.const _).mul nw))).ig
    intro t
    unfold g h w q volumeRate
    linarith only [volume_point (m t) (hp t)]
  rw [ng.mass_add (((Nice.const _).mul nh).add ((Nice.const _).mul nw)),
      nh.masseq nw,eg,eh,ew] at hk
  unfold q at hk
  linarith only [hk,he]

theorem cap (hm : Schedule M m) (hs : A m = B m)
    (hc : I m + 0.049*B m ≤ 0) :
    B m ≤ 3/4 ∧ B m ≤ 3/4 + 6.35*(0.049*B m + I m) := by
  have h1 : B m ≤ 1 := by
    have hh := volume_sq hm
    rw [hs] at hh
    by_contra! h
    linarith only [hh,h,sq_nonneg (B m-1)]
  have hq (t) : Clock.backward m t ^ 2 ≤ 0.817*B m := by
    have hr : Real.sqrt (2/3) ≤ 0.817 :=
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    rw [←hs]
    exact (projected_X hm _).trans (mul_le_mul_of_nonneg_right hr
      (unit.mass_nn (fun u _ => (m u).an)))
  have h2 : B m ≤ 0.85 := by
    have he := total (r:=0.85) hm (fun t => Or.inl ⟨rfl,?_⟩)
    · linarith only [he,hc,hs]
    · apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs]
      linarith only [hq t,h1]
  have he := total (r:=0.75) hm (fun t => Or.inr ⟨rfl,?_⟩)
  · constructor <;> linarith only [he,hc,hs]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [hq t,h2]

end Impact.Whole

