import Impact.Rate.Stretch
/-! Insert a zero trading interval of length h at c, then compress time.
The linear moments of any pointwise observable vanishing at zero are preserved up to scale. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def early (c : ℝ) (f : ℝ → ℝ) := (Iic c).indicator f
def late (c : ℝ) (f : ℝ → ℝ) := (Ioi c).indicator f
def insertGap (h c : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  liftAt h 0 (early c f) t + liftAt h h (late c f) t
def clipTo (I : Cell) (f : ℝ → ℝ) := I.dom.indicator f

variable {f g : ℝ → ℝ} {h t c : ℝ}

theorem held_early (hf : Held f) (c : ℝ) : Held (early c f) := by
  refine ⟨hf.nice.ind measurableSet_Iic,fun t ht => ?_⟩
  unfold early indicator
  split
  · exact hf.off t ht
  rfl

theorem held_late (hf : Held f) (c : ℝ) : Held (late c f) := by
  refine ⟨hf.nice.ind measurableSet_Ioi,fun t ht => ?_⟩
  unfold late indicator
  split
  · exact hf.off t ht
  rfl

theorem nice_insert (hf : Held f) (hh : 0 ≤ h) (c : ℝ) : Nice (insertGap h c f) :=
  (lift_held (held_early hf c) le_rfl hh).nice.add (lift_held (held_late hf c) hh le_rfl).nice

theorem add_parts (c : ℝ) (f : ℝ → ℝ) : (fun t => early c f t + late c f t) = f := by
  ext t
  rcases le_or_gt t c with ht|ht
  · simp [early,late,ht,not_lt.mpr ht]
  simp [early,late,ht,not_le.mpr ht]

theorem insert_mass (hf : Held f) (hh : 0 ≤ h) (c : ℝ) :
    (1+h)*unit.mass (insertGap h c f) = unit.mass f := by
  have he := held_early hf c
  have hl := held_late hf c
  unfold insertGap
  rw [ ((lift_held he le_rfl hh).nice.mass_add (lift_held hl hh le_rfl).nice),
    mul_add,Cell.mass,Cell.mass,scaled_mass he.off le_rfl hh,scaled_mass hl.off hh le_rfl,
    ←integral_add he.nice.ig hl.nice.ig,add_parts]
  rfl

theorem gaps (hh : 0 ≤ h) (c t : ℝ) (f : ℝ → ℝ) :
    insertGap h c f t = if (1+h)*t ≤ c then f ((1+h)*t)
      else if c < (1+h)*t-h then f ((1+h)*t-h) else 0 := by
  simp only [insertGap,liftAt,early,late,indicator,mem_Iic,mem_Ioi,sub_zero]
  split_ifs <;> first | ring1 | linarith

theorem insert_map (hh : 0 ≤ h) (c : ℝ) (f P : ℝ → ℝ) (hp : P 0=0) :
    (fun t => P (insertGap h c f t)) = insertGap h c (fun t => P (f t)) := by
  ext t
  rw [gaps hh,gaps hh]
  split_ifs <;> simp only [hp]

theorem insert_expense (hf : Held f) (hh : 0 ≤ h) (c : ℝ) :
    (1+h)*expense (insertGap h c f) = expense f := by
  have h1 : Held (fun t => f t ^ 2) :=
    ⟨hf.nice.power 2,fun t ht => by rw [hf.off t ht];norm_num⟩
  have h2 : Held (fun t => |f t|) := by
    have hm := hf.nice.meas
    obtain ⟨C,hf'⟩ := hf.nice
    exact ⟨⟨C,continuous_abs.measurable.comp hm,fun t => by rw [abs_abs];exact hf'.bound _⟩,
      fun t ht => by rw [hf.off t ht,abs_zero]⟩
  rw [expense,insert_map hh c f (fun t => t^2) (by norm_num),
    insert_map hh c f abs abs_zero,mul_add,insert_mass h1 hh,insert_mass h2 hh]
  rfl

theorem change_cut (hh : 0 ≤ h) (I : Cell) (f : ℝ → ℝ) :
    (fun t => insertGap h I.b f t - insertGap h I.a f t) =
      liftAt h h (diff (clipTo I f) h) := by
  ext t
  rw [gaps hh,gaps hh]
  simp only [liftAt,diff,sub_add_cancel,clipTo,Cell.dom,indicator,mem_Ioc]
  have ht := I.lt
  split_ifs <;> first | ring1 | grind

end Impact.Rate

