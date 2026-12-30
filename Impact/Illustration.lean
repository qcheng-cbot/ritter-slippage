import Impact.Certificate
/-!
A small lower bound from exactly three intervals. The first five fields
of each rate are the endpoints, buy share and two root speeds, in units
1/16, 1/5 and 1/4 respectively. The last two fields enclose row charges.
-/
namespace Impact.Illustration
open Cert

def sc : Scale := ⟨16, 4, 5, 100000000, by decide, by decide, by decide, by decide⟩

def rates : List Rate := [
  ⟨0, 1, 3, 1, 4, 86311260, 0⟩,
  ⟨1, 12, 0, 0, 1, 1136444225, 0⟩,
  ⟨12, 16, 1, 5, 1, 0, 2315905745⟩]

def boxes : List (List Box) := [
  [⟨595238,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩],
  [⟨46052997,39548308,595238,0⟩, ⟨39548308,0,0,0⟩, ⟨0,0,0,0⟩],
  [⟨76190476,68053493,46052997,39548308⟩, ⟨68053493,6734350,39548308,0⟩, ⟨6734350,0,0,0⟩]]

theorem checked : verify sc rates 2192 100000 boxes = true := by decide +kernel

theorem lower : (2192:ℝ) / 100000 < threshold :=
  verify_sound sc rates 2192 100000 boxes checked

end Impact.Illustration
