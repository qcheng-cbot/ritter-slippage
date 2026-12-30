import Impact.Rank.Ledger
import Impact.Cone.Linear
import Impact.Sheets.C0.Outside
namespace Impact.Sheets.C0
open Rank Cone
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem outside {x y e : ℝ} (h : Ledger sites x y e) (hg : Exterior x y)
    (hc : e < x^2+y^2) : x^2+y^2 ≤ (x^2+y^2+e)/2 := by
  have out0 : angle0.gives x y ((x^2+y^2+e)/2) :=
    Dir.exterior band0 (h.edges anchor margins slope0 caps0 funded funded_all cap0 cover0) hg hc
  have out1 : angle1.gives x y ((x^2+y^2+e)/2) :=
    Dir.exterior band1 (h.edges anchor margins slope1 caps1 funded funded_all cap1 cover1) hg hc
  have out2 : angle2.gives x y ((x^2+y^2+e)/2) :=
    Dir.exterior band2 (h.edges anchor margins slope2 caps2 funded funded_all cap2 cover2) hg hc
  have out3 : angle3.gives x y ((x^2+y^2+e)/2) :=
    Dir.exterior band3 (h.edges anchor margins slope3 caps3 funded funded_all cap3 cover3) hg hc
  have out4 : angle4.gives x y ((x^2+y^2+e)/2) :=
    Dir.exterior band4 (h.edges anchor margins slope4 caps4 funded funded_all cap4 cover4) hg hc
  have out5 : angle5.gives x y ((x^2+y^2+e)/2) :=
    Dir.exterior band5 (h.edges anchor margins slope5 caps5 funded funded_all cap5 cover5) hg hc
  have out6 : angle6.gives x y ((x^2+y^2+e)/2) :=
    Dir.exterior band6 (h.edges anchor margins slope6 caps6 funded funded_all cap6 cover6) hg hc
  have out7 : angle7.gives x y ((x^2+y^2+e)/2) :=
    Dir.exterior band7 (h.edges anchor margins slope7 caps7 funded funded_all cap7 cover7) hg hc
  apply Fence.finish
  · refine Fence.step cone0 out0 ?_
    refine Fence.step cone1 out1 ?_
    refine Fence.step cone2 out2 ?_
    refine Fence.step cone3 out3 ?_
    refine Fence.step cone4 out4 ?_
    refine Fence.step cone5 out5 ?_
    refine Fence.step cone6 out6 ?_
    exact Fence.last cone7 out7
  · refine Fence.step cone0 (Dir.flip _ out0) ?_
    refine Fence.step cone1 (Dir.flip _ out1) ?_
    refine Fence.step cone2 (Dir.flip _ out2) ?_
    refine Fence.step cone3 (Dir.flip _ out3) ?_
    refine Fence.step cone4 (Dir.flip _ out4) ?_
    refine Fence.step cone5 (Dir.flip _ out5) ?_
    refine Fence.step cone6 (Dir.flip _ out6) ?_
    exact Fence.last cone7 (Dir.flip _ out7)
theorem restricted {x y : ℝ} (h : Bad sites x y) : ¬ Exterior x y := by
  obtain ⟨e,hp,he⟩ := h
  intro hg
  linarith only [outside hp hg he,he]

end Impact.Sheets.C0
