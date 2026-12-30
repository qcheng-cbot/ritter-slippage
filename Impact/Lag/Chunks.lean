import Impact.Lag.Machine
import Mathlib.Tactic.Eval

/- Declarations storing intermediate values use eval% strictly to
*propose* a closed term. Every equality to such a value is proved by
the kernel. No assertion of correctness of the interpreter is used. -/
namespace Impact.Lag

deriving instance Lean.ToExpr for Report
deriving instance DecidableEq for Report

theorem link_eq {b : ℕ} {s : Cert.Scale} {i : ℕ} {l m : Data} {u v : Report}
    (hl : l.process b s i = u) (hm : m.process b s (i+u.n) = v) :
    (Data.link l m).process b s i = Report.join b u v := by
  simp only [Data.process,hl,hm]
end Impact.Lag
