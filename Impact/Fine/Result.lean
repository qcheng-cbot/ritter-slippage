import Impact.Fine.Part0
import Impact.Fine.Part1
import Impact.Fine.Part2
import Impact.Fine.Part3
import Impact.Fine.Part4
import Impact.Fine.Part5
import Impact.Fine.Part6
import Impact.Fine.Part7
import Impact.Fine.Part8
import Impact.Fine.Part9
import Impact.Fine.Part10
import Impact.Fine.Part11
import Impact.Fine.Part12
import Impact.Fine.Part13
import Impact.Fine.Part14
import Impact.Fine.Part15
namespace Impact.Fine
theorem allGood : Good sc cells cells :=
  join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (good0) good1) good2) good3) good4) good5) good6) good7) good8) good9) good10) good11) good12) good13) good14) good15
theorem witness :
    (Cert.grid sc cells ordered).Balanced (Cert.profile sc cells) ∧
    (Cert.grid sc cells ordered).J (Cert.profile sc cells) +
      (1229730213:ℝ)/50000000000 * (Cert.grid sc cells ordered).D (Cert.profile sc cells) < 0 :=
  valid sc cells ordered _ _ fee allGood

theorem lower : (1229730213:ℝ)/50000000000 < threshold :=
  Tiles.lower (Cert.grid sc cells ordered) (Cert.profile sc cells) witness.1 witness.2
end Impact.Fine
