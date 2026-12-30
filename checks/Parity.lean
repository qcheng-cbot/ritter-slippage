import Impact.Horizon.Classifier

/-! Generated boundary cases for comparison with the independent script.
The triples are ratios of small integers. Integers i=1,...,500 give
3,500 valid inputs across both boundary equalities and both signs. -/
namespace CrossTest
open Impact.Horizon

def unit (i k : ℕ) : ℚ := ((i * k + 1) % 197 + 1 : ℕ) / (((i + 2*k) % 181 + 1 : ℕ):ℚ)

def row (i : ℕ) : String := Id.run do
  let x := unit i 13
  let a := unit i 37
  let v := unit i 71
  let e := unit i 97
  let w := x^3*a*v
  let p := (lower*w)^2
  let q := (upper*w)^2
  let mut result := ""
  for n in [p,p*99/100,(p+q)/2,q,2*q,-1,0] do
    let c := classify (x^4) a (v^2) e (n/e)
    let ch := match c with
    | .safe => 'S'
    | .negative => 'N'
    | .unresolved => 'U'
    | .invalid => 'I'
    result := result.push ch
  return result

#eval show IO Unit from do
  for i in [1:501] do
    if row i != "NNUSSNN" then throw (IO.userError s!"Mismatch at input {i}.")
  IO.println "3500 rational product tests passed."

end CrossTest
