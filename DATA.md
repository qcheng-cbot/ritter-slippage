# Reproducing the two numerical certificates

All terminating decimals used as bounds are exact rationals. The floating-point discovery runs have no logical role. The data allow the checks to run without an optimizer. Work in a disposable copy. Run the scripts from its top-level directory with Python assertions enabled.

## The lower endpoint

| Item | Where to inspect it | Meaning |
| --- | --- | --- |
| 256 nonuniform cells | scripts/ref256, Impact/Witness.lean, checks/independent.py | A smaller example for the theory of realizable profiles |
| 1,024 cells | scripts/ref1024, Impact/Fine, checks/fine.py | Main paper, Appendix I. A separate verifier uses the changes in the two cell averages |
| 131,072 equal cells | Impact/Lag/Constants.lean, Part00.lean through Part31.lean, Tape.lean and Edge.lean | The final table, carry bounds, strict lower endpoint and explicit continuous witness |
| Integer cross-check | checks/lag.py and logs/lag.txt | Independent decimal convolution, signed-bound checks and samples of continuous playback |

There are 32 large input files with 4,096 cells apiece. The 8,590,000,128 cell pairs include the diagonal. The packed arithmetic uses base 2^384 for the triple products. The bound on carries follows from the sums of the nonnegative digits. The independent script uses a different base and a separate signed calculation. The lower table value is strictly larger than 0.02459461718255046. The explicit path at or below 0.02459461718255 and its cost margin have their own proof. These are separate results. Numerical tests on single times cannot verify the integral or continuity of a path.

## The upper endpoint

The universal theorem `Impact.Sheets.upper` follows from a statement about arbitrary balanced tables. The auxiliary grid is independent of the trading grid. No step assumes that the trade visits a fixed finite set of prices, orders or times.

1. **Base inequality.** Input in scripts/mesh560 and scripts/bands.py. Inspect Impact/Gap/Data.lean, WitnessData.lean, WitnessPart0.lean through WitnessPart18.lean and Witness.lean. There are 561 knots and 560 segments, with 626,080 corner comparisons on strictly ordered pairs of segments. The 1,946 bands require 9,730 polynomial checks. The scaled Gram matrix uses diagonal reserve 561 × 10^19, signed digit offset 10^18 and residual allowance 10^19. The maximum absolute residual is 1,607,126,664,601,727,503. The independent script uses a separate substitution and integer arithmetic.
2. **Fifteen projections.** Each file scripts/sheet followed by a single label from 0, a, b, c, d, e, f, h, i, j, k, l, m, n, o specifies one comparison. The proof files are under Impact/Sheets/C followed by that label. The matrices are upper triangular two by two after division by 10^6. They act on the two projections from the first comparison. Each one has its own inequality. For the auxiliary Gram matrices the digit offset is 3 × 10^18, the base is 2^144 and the row sum is at most 2^71. The largest absolute residual is 6,030,828,308,117,695,941, below 10^19. The base and projection checks have different offsets.
3. **Time between knots.** Nine interpolation checks per comparison bracket five fields. For each of 19 adjoints, four polynomial checks bound its two components as functions of time and four more bound the products after changing coordinates. In checks/envelopes.py the latter four are checked afresh for every projection. The former four are shared once the data are compared. This gives 560 × (15 × (9 + 76) + 76) = 756,560 coefficient comparisons of homogeneous polynomials. These counts refer to tests of whole polynomials.
4. **Covering all possible prices.** The tree in scripts/rays has 3,097 leaves and depth 55. Four leaves meet the origin test, the other 3,093 are assigned to a sign of one of 133 disk pairs. A corner test and concavity extend the result to every point in a leaf. The central and unbounded ranges use eight sectors. In the scaled coordinates the small-radius bound is on the squared norm, 11,520,000. The matching support parameter is at most 2/5. See Impact/Rank/Margin.lean and the tests in checks/radial.py.
5. **Polynomial signs.** The 133 disk comparisons at 561 knots and four sign pairs give 298,452 quartic families. They use 1,079,605 subintervals. The two exterior checks contribute 10,206 and 68,641 more, for a total of 1,158,452. The individual budget ratios, together with the branch counts for the polynomial checks, can be traced through the independent arithmetic in checks/radial.py. The most saturated disk budget has slack less than the relative precision of ordinary binary64 arithmetic. A numerical optimizer's output could not certify this step.

## Which program verifies which claim

- `checks/reproduce.py` recreates 44 generated inputs and `checks/regenerate.py` recreates 616 projection files, comparing the results with the distributed Lean sources byte for byte.
- `checks/independent.py`, `checks/envelopes.py` and `checks/radial.py` use separate arithmetic for the main finite data. They are useful to locate mistakes without rerunning the entire proof. They do not establish the passage to continuous time.
- `checks/Negative.lean` includes deliberately damaged cases and controls. The universal implications are proved separately on valid inputs.
- `checks/ScaleAudit.lean` includes the expanded integral tests. The root `Impact/Horizon/Answer.lean` uses the series `Impact.Series.term`. The faster asymptotic rate on fixed grids uses the distinct series `Impact.Detail.term`. Each is proved to sum to the same threshold.
- The main build, the 336 kernel replay batches and the audit files have different purposes. The audits report statements and dependencies. Kernel replay rechecks declarations after importing predecessors. The SHA-256 summary checks origin-independent consistency of the source fingerprints with those records. It cannot replace a fresh replay.

The draft makes no claim about the historical priority of the constants, the feasibility of the profiles on an exchange or the sufficiency of 0.0248.
