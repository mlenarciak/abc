# Three shifts and exponential Witt length

[Paper](../../../papers/three-shifts.pdf) · [TeX](../../../papers/three-shifts.tex) · [Lean entry](lean/AuditLength.lean) · [Verification](VERIFICATION.txt)

Consider the [three coordinate systems](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L1452-L1460) used in OpenAI’s proof of integer $abc$. For a nonzero polynomial of weighted degree at most $D$, take two orders in each system. The first is the least weight of $X$ in any monomial. The second is the order in $G_0$ after $X=G^2$. Suppose their three-system means are at least $(1-v)D/2$ and $(1-u)D/2$, respectively.

For $0<\varepsilon<1/100$ the paper gives the following necessary bounds on the Witt length $s$.

| Tolerances $(v,u)$ | If $p\ge s$ | Every odd prime |
| --- | --- | --- |
| [Prescribed point](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L981-L1012) $(2\varepsilon,8\varepsilon)$ | $4+\exp(1/(40\varepsilon))$ | $4+\frac12\exp(117/(4760\varepsilon))$ |
| [Counting conditions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L1039-L1053) in all three systems $(\varepsilon/2,4\varepsilon)$ | $4+\frac53\exp(1/(14\varepsilon))$ | $4+\exp(117/(1658\varepsilon))$ |

These are restrictions on an auxiliary polynomial. They give no new bound on heights of integer triples by themselves.

## Proof and scope

| Argument | Status |
| --- | --- |
| [Simultaneous additive shifts](lean/ABCHeight/Interpolation/Simultaneous.lean) | Lean proves Theorem 3 for arbitrary fields of prime characteristic. The marks must be linearly independent over the prime field. |
| [Three marks](lean/ABCHeight/Interpolation/ThreeMarks.lean) | The floor sum and the full-rank range $r<p^3$ are specialized in Lean. |
| Construction of the sections, successive coefficients, width estimate and reciprocal substitution | Written proof in Sections 6–11. This supplies the data required by Lean. |
| [From translations to length](lean/ChartsToLength.lean) | Given the polynomials and the initial degree inequalities, Lean derives the bound with floors and the four length estimates. |
| [Harmonic comparison](lean/HarmonicComparison.lean) and [degree estimates](lean/DegreeBounds.lean) | Lean checks the recurrences, the two error terms, all four initial indices and the logarithmic comparisons. |
| Sharp threshold $r=p^d$ for $d$ independent shifts | Written proof in Section 14 using an additive polynomial on their span. |

Read `Initial` and `Charts` for the precise input to the four Lean theorems. The parameter `n` is the last index $s-1$. The positive factor `scale` converts integer polynomial degrees to the units in which the last section has degree one. The Lean proof of Theorem 3 chooses its own samples for the power sums, then descends from the algebraic closure.

## Verify

Use the [pinned Mathlib checkout](../README.md#verify) in the same shell. Run the following in this directory.

```bash
set -euo pipefail
python3 -B lean/check.py --sources
for file in tests/check*.py
do
    python3 -B "$file" | diff -u "${file%.py}.txt" -
done
python3 -B lean/check.py --mathlib "$work/mathlib4" --fresh
```

The [source manifest](lean/sources.json) includes 37 modules. The checker compiles with warnings as errors, checks the 47 [axiom reports](VERIFICATION.txt), replays the modules against their imports and replays the entire entry from an empty environment. The [finite checks](tests) cover rank, translations, reciprocal substitutions, floor corrections and the four rates.

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
