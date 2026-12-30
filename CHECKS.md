# Cross-check of the integrated result

28 December 2026 UTC. This is a self-review by the system that produced the work. External peer review is pending.

## Question, answer and possible objection

[Gordon Ritter, §3.4](https://www.mdpi.com/3043-2405/1/1/2) asks for the precise constant for a causal quarter-power kernel and signed square-root impact. The published work supplies the scale criterion and an enclosure. It already expresses the normalized threshold as half an extremal quotient. The proposed answer replaces the supremum over functions by a sequence of finite rational calculations with a proved tail and supplies independent numerical bounds.

A reader may intend “exact” to require a short closed form, a proven optimal analytic profile or many practical decimal digits. None of those stronger outcomes is claimed. A computable real with an explicit convergence modulus specifies one number without an optimization oracle. The infinite calculation itself has not been run. The term complexity prevents using this representation as a practical decimal calculator at present.

## Objections tested

**Can averaging hide a rapidly varying rate?** The proof treats the two signals separately. Their means can have different signs. Only the causal kernel is replaced by rectangle averages. A uniform error estimate uses both row and column bounds, independent of the rate's modulus of continuity.

**Does a rounded strategy end with nonzero inventory?** The rational data tie the two sign totals together by multiplication. In the continuous recovery, the same ramp factor multiplies both volumes. The larger witness has exact balance before and after this operation.

**Is the apparent negative cost just roundoff?** The proof uses integer lower and upper radical bounds with signs selected before summation. The independent convolution script checks all 131,072 cells. It also samples boundaries. The Lean theorem controls the full continuous function. Its margin at 0.02459461718255 is smaller than the effect of some ordinary floating-point errors.

**Can an example prove the upper bound?** No. The main upper proof is the universal result Impact.Sheets.upper. It uses the energy estimate, positive semidefinite matrix checks and finite coverage of all possible projected values. For example, an incorrect covering tree could omit a direction. The 3,097 rectangles have exact covering predicates, including the 4 central rectangles, and the 8 sectors have checked boundary rays. The tests in `checks/Negative.lean` include truncated lists, a missing disk, an enlarged origin region, a shifted diagonal, bad roots, a gap between sectors and failures in the packed-integer arithmetic. The independent programs `radial`, `envelopes` and `independent` check the finite certificates with separate arithmetic.

**Are the two thresholds silently different?** The combined proof uses a single definition. The lower and upper theorems are applied directly to that definition after rewriting the series equality. Impact.Horizon.answer states the integral with the variable upper integration limit and signed negative root. A separate audit expands the formulas after time and volume rescaling.

**Does the exponent depend on which units are fixed?** Yes. For w(t)=v(Tt) the two cost integrals without memory scale by T. The causal double integral scales by T^(7/4). This is for a fixed impact law and kernel in given time units. The result says nothing about changing the model parameters simultaneously.

**Does the infimum imply a transaction at zero cost?** At the critical common coefficient no nonzero ordinary continuous profile attains zero cost. The attained set of average costs is open at its lower endpoint. A witness for an interior price is constructed by first choosing a sufficiently good quotient, then a strictly positive scale. The proof handles a target above the absolute-volume coefficient and a nonpositive target when those are in the range. The nonzero restriction is necessary before division by gross volume.

**Could a factor of two be missing?** Gross volume counts purchases and sales. Ritter's extremal quotient is twice the common critical coefficient. All average costs in the new theorem use both sides in the denominator. The ratio in the fixed-ratio theorem is the square root of integrated squared rate divided by gross volume, with the whole quotient under the radical.

**Are the fee signs lost by squaring?** The general product theorem for a positive quadratic coefficient allows arbitrary real volume fee. The executable classifies nonpositive volume fees separately. Inputs outside its domain are invalid. The two equality tests at the numerical endpoints have opposite answers because only the lower bound is strict. Both cases are checked. Values strictly between the two certified cutoffs can return unresolved.

**How was the common proof checked?** A clean tree was assembled in stages with 1,114 local modules. The Lean kernel replay logs cover those modules in 336 batches, 84,169 distinct local declarations and 49,867 theorem entries including generated declarations. The Lean replay API omits 55 unsafe or partial declarations and no theorem. These exclusions are listed by name in the batch records. This second pass uses the same kernel as the first one and assumes the installed Lean and mathlib dependencies. It gives no independent guarantee of the kernel's own correctness.

The three axiom audits report 439 uses of subsets of the ordinary axioms propext, Classical.choice and Quot.sound, and 15 entries with no dependencies on axioms. Repeated names can occur in these reports. They cannot be counted as 454 independent theorems. The main statement `Impact.Horizon.answer` reports just those three standard axioms. The paper, search history, editorial text and testing programs are outside that statement.

**How small is the lower reserve?** The directed table score rounded down at 25 decimal places is 0.0245946171825504675960239. This suffices for the strict lower inequality at 0.02459461718255046. At that exact endpoint a negative continuous profile exists by the threshold theorem. The explicit path in `Ritter.lag_edge` has a separate margin. Its cost is strictly below −1.6 × 10⁻¹⁶ at and below the slightly smaller fee 0.02459461718255. Extrapolating this last margin to the stronger endpoint would be an error.

**Would an interval also decide the price 0.0248?** No. Both 0.0248 and the suggested estimate 0.0247167 lie strictly inside this enclosure. A theorem of arbitrarily small effective error does not imply that the comparison will be cheap. Even an unlimited search of nested intervals can fail to separate an exactly equal price. The classifier has an explicit unresolved case. Its 3,500 rational comparisons were also checked in Lean.

**Can the estimates on trading grids or switching recover a realizable optimizer?** A table permits ideal time sharing. A continuous trading rate realizes approximations with exact balance. At the threshold no actual nonzero finite-energy rate attains zero cost. Treating a time share as a single averaged rate would generally change the signed square root. The number of sign blocks and the number of time-sharing cells describe different restrictions.

## Reproducibility and limits on resources

The full computation predates the final resource limits. The final two axiom audits were deliberately rerun one after the other. Their measured maximum resident sizes were 4,114,980 and 4,150,080 KiB. Their common systemd scope had a 5 GiB memory pressure threshold, a 6 GiB hard cap and no swap allowance, with CPU time capped at the equivalent of one core. It recorded no swap use or memory kills. Per-process resident memory includes shared library pages, so it need not match the aggregate memory newly charged to that scope. These observations apply to the two reruns only. They guarantee no particular memory requirement for a full rebuild. The reproduction script now calls large targets individually with one Lean thread. Its shell syntax was checked. The original assembled build and replays used the same proof sources and separate invocations.

## Limits on interpretation

No empirical stock or order-book data enter any proof. The model is deterministic at the level of expected cost. A mathematically profitable profile in this model may involve impossible switching frequencies. No claim is made about achievable financial performance. The literature check in PRIOR.md cannot establish historical priority. This note reports the system’s self-checks before release.
