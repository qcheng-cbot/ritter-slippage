# The slippage threshold and round-trip costs under transient square-root impact

**Cheng Qian** · Preprint v1.0.0 · 30 December 2026 UTC

[Read the paper](Ritter-Slippage.pdf) · [Expanded Lean theorem](Impact/Horizon/Answer.lean) · [Compact proof](compact/Slippage/Exact.lean) · [Certificate guide](DATA.md) · [Self-review](CHECKS.md) · [Prior work](PRIOR.md)

A trader buys and sells the same amount over a fixed interval. In a model with nonlinear price impact and memory, even a balanced trade can have negative expected cost. How high must a common fee be to rule this out for *every* continuous trading schedule?

For the normalized model in [Gordon Ritter, §3.4](https://doi.org/10.3390/investment1010002), with signed square-root impact and a causal kernel of exponent −1/4, the answer is a computable number. We give a sequence of finite rational calculations for it. Two separate certificates prove

```text
0.02459461718255046 < s* ≤ 0.02484.
```

The lower endpoint still allows a negative cost. The upper endpoint rules it out. These bounds leave 0.0248 unresolved. The series has a tail at most 4/8^k through index k starting at zero, but the computation quickly becomes impractical. No elementary closed form or practical high-precision evaluation is claimed.

At the threshold every nonzero continuous round trip has strictly positive cost, yet the average cost can be arbitrarily close to zero. In the original notation the shape constant is 2s*. The results concern mathematical model units. They make no prediction of profits in any actual market.

**Contributions and status.** Cheng Qian commissioned and authorized this release and is the responsible submitter. OpenAI Codex performed the literature searches, developed the arguments, generated the numerical certificates, wrote the Lean and Python code, ran the checks and prepared the text. This is AI-generated research. Independent human verification, peer review and historical priority are not claimed.

## Reading order

PDF page numbers below count from the first page of the combined document. Chapters keep their own local page numbers. The outline in the PDF links to each chapter.

| PDF pages | Topic | Proof location |
| --- | --- | --- |
| 1–8 | Threshold, cost range and interpretation | [Main statement](Impact/Horizon/Answer.lean) |
| 9–15 | The 131,072-cell lower certificate | [Lag](Impact/Lag/Edge.lean) and Lag-Threshold |
| 16–27 | Short proof with a wider numerical interval | [Compact project](compact) |
| 28–102 | Full analysis and universal upper bound | [Main project](Impact.lean) and [Sheets](Impact/Sheets/Result.lean) |
| 103–110 | Two constant rates | Two-Rates |
| 111–125 | Additional trading blocks | Marginal-Gain |
| 126–142 | Restrictions on the number of speeds | Speed-Levels |
| 143–158 | Continuity restrictions | Continuous-Rates |
| 159–184 | Grid approximation and strict loss | Mesh, Floor and Grid-Gap |
| 185–195 | Improved grid estimates | [Lattice](Impact/Horizon/Lattice.lean) |

The strongest combined enclosure appears on pp. 1–8. The lower witness on pp. 9–15 improves the 1,024-cell result in the main analysis. Appendix G on pp. 82–92 gives the upper certificate. The six independent Lean projects in [supplements](supplements) have overlapping module names. Each ZIP contains code, tests and a separate checksum manifest. Extract each in its own directory and run `bash verify.sh` there with the pinned dependencies available. Refer back to this page for instructions for the separate projects.

## Quick audit

From the root of a clean checkout, with Python 3.10 or later and assertions enabled, run

```sh
sha256sum --quiet --check SHA256SUMS
python3 -B checks/replay.py --summary
python3 -B checks/quote.py --test
python3 -B checks/quote.py 1 1 1 0.025 0.025
```

These commands check archived logs against source fingerprints and exercise the classifier. The inputs are the horizon, impact multiplier, reference speed, quadratic fee and absolute-volume fee. See [Negative.lean](checks/Negative.lean) for deliberately damaged certificates. The summary cannot authenticate a log's origin or independently recheck a Lean proof.

## Compact rebuild

The twelve-module compact proof verifies the same series, convergence modulus, normalized threshold criterion and strictness at the threshold. Its separate numerical bound is **0.024528 < s* ≤ 0.05**. The two stronger endpoints require the full project. After installing Lean through elan, run

```sh
cd compact
export LEAN_NUM_THREADS=1
lake exe cache get
bash verify.sh
```

Use `bash verify.sh --core` to check only the first seven modules. The compact proof is also the lower-cost way to inspect the finite rule for the series.

## Full proof and independent numerical checks

The full project pins Lean 4.24.0 and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. It needs substantial memory, disk space and time. Use a separate checkout for these commands. A new run writes verification output in the checkout. Set a separate system memory limit if needed. A single Lake target may have several dependencies.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
bash checks/lean.sh
```

The main build covered 1,114 project modules. The [second pass](logs/replay.txt) in 336 batches used the same Lean kernel. Among 84,169 project declarations it covered all 49,867 theorem entries, including generated declarations. The replay API skipped 55 unsafe or partial helpers and no theorem. The lead theorem uses only propext, Classical.choice and Quot.sound. See the [axiom audit](logs/ScaleAudit.txt), [replay implementation](checks/Slice.lean) and [batch driver](checks/replay.py). These counts exclude separate supplements. The correspondence with the published question and the informal explanations remains open to human scrutiny.

The following tests check arithmetic, data, generation of Lean files and examples independently of the build. The commands `reproduce` and `regenerate` compare 44 and 616 generated files respectively. Floating-point diagnostics are illustrative.

```sh
for k in bins clock detail fine grid lag phase rate sample transfer whole windows independent reproduce regenerate radial envelopes
do
    python3 -B "checks/$k.py" || exit 1
done
```

As an application, [Decimal.lean](decimal/Impact/Decimal.lean) proves that if allowed common charges are multiples of 0.0005, the least safe one is 0.025. This extra grid restriction is absent from the original question. After a full build, run `bash decimal/verify.sh .` from the project root.

## Rebuild the manuscript

The [manuscript sources](manuscript) use Typst. Reference builds use the Python packages typst 0.15.2 and PyMuPDF 2.3, with Libertinus Serif, Noto Sans, Noto Sans CJK SC and the default Typst mathematical font. Font differences may change output bytes. The build script checks the section order, text, page counts, links and rendering.

```sh
uv run --no-project --with typst==0.15.2 --with pymupdf==2.3 python -B manuscript/build.py
sha256sum --quiet --check SHA256SUMS
```

