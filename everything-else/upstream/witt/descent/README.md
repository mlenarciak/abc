# Amplitude descent and exponential Witt length

[Paper](../../../papers/amplitude-descent.pdf) · [TeX](../../../papers/amplitude-descent.tex) · [Polynomial theorems](lean/PolynomialBounds.lean) · [Length estimates](lean/TenRanges.lean) · [Verification](VERIFICATION.txt)

The local conditions impose a minimum length $s$ on two Witt vectors. In each row, use the three coordinate systems of [Three shifts](../length/README.md), as well as both vanishing requirements in Theorem 1 of the paper. All logs are natural.

| Setting | Characteristic | Powers tested | Necessary lower bound on $\log(s-1)$ |
| --- | --- | --- | --- |
| Prescribed point | $p\ge79$ | 2 to 37 | $1/(18.31424\,\varepsilon)-0.464$ |
| Counting | $p\ge43$ | 2 to 21 | $1/(5.97372\,\varepsilon)-0.083$ |
| Prescribed point | All odd primes | 2 | $1/(29.74522\,\varepsilon)-0.256$ |
| Counting | All odd primes | 2 | $1/(8.83062\,\varepsilon)-0.112$ |

For $p\ge101$ the first two offsets improve to $-0.461$ and $-0.069$. Section 6 includes four further estimates using squares and either cubes or fourth powers. All ten apply for $0<\varepsilon<1/100$ with no upper bound on $s$ in terms of $p$.

These are restrictions on a construction. They do not give a new bound on the height of integer $abc$ triples.

## The proof

Take a nonzero polynomial in $B,Y_2,\ldots,Y_r$, with weights $1,2,\ldots,r$. Assume the homogeneity, divisibility and degree conditions in Section 2. Translate the variables by $\lambda(z^2,\ldots,z^r)$ and take the coefficient of the highest power of $\lambda$. That coefficient is invariant under translation in the direction of the curve and its tangent. After removing the diagonal factor at $z=B$, the first surviving coefficient at $z=0$ loses two variables. Iteration and a count of the roots of univariate polynomials give the degree estimate. A determinant of a Hankel matrix raised to a power attains equality in Proposition 2 at every rank. Proposition 3 gives the written proof of equality.

## What Lean proves

The [admissible polynomials](lean/ABCHeight/Descent/Admissible.lean) use variable index $i$ for the slot of weight $i+2$. The [attainability predicate](lean/Attainable.lean) lets the field, polynomial, scale and distinct translation labels vary. The eight statements in [PolynomialBounds.lean](lean/PolynomialBounds.lean) give weight bounds for these actual polynomials, with no premise about Witt vectors. All names start with `ABCHeight.Descent`.

| Component | Lean entry points |
| --- | --- |
| Highest coefficient and both translations | [Tangent invariance](lean/ABCHeight/Descent/Amplitude.lean) · [Two slots](lean/ABCHeight/Descent/Quotient.lean) |
| Diagonal and transverse orders | [Root multiplicities](lean/WeightedLabels.lean) · [Probe divisibility](lean/ABCHeight/Descent/Transverse.lean) · [One step](lean/ABCHeight/Descent/Stage.lean) |
| Repetition | [Iterated bound](lean/ABCHeight/Descent/Iterated.lean) · [Hasse coefficient](lean/ABCHeight/Descent/Extraction.lean) |
| Label costs | [Mixtures](lean/LabelMixtures.lean) · [Positive parts](lean/PositiveParts.lean) · [Grid bound](lean/GridBound.lean) |
| Degree at arbitrary rank | [Prefix step](lean/PrefixStep.lean) · [Induction](lean/DegreeInduction.lean) |
| Finite arithmetic | [Integer tables](lean/IntegerTable.lean) · [Kernel decisions](lean/IntegerChecks.lean) · [Real inequalities](lean/RealTable.lean) |
| Length comparison | [Centered logarithm estimate](lean/LengthTail.lean) · [Initial terms](lean/InitialOrders.lean) · [Ten conclusions](lean/TenRanges.lean) |

The length theorems assume [Sections](lean/PolynomialSections.lean). This means a normalized sequence of degrees with the initial two-step inequalities, and a polynomial at each rank with enough weight. The final index is $n+1=s-1$. Section 4 of the paper derives these hypotheses from the Witt tests, using the [earlier paper](../../../papers/three-shifts.pdf). That reduction is a written proof. The Lean proof starts at the polynomial sections.

## Verify

Use the [pinned Lean and Mathlib setup](../README.md#verify) in the same shell. Run from this directory.

```bash
set -euo pipefail
python3 -B lean/check.py --sources
for t in check_descent test_descent test_transport
do
  python3 -B "tests/$t.py" | diff -u "tests/$t.txt" -
done
python3 -B lean/check.py --mathlib "$work/mathlib4" --fresh
```

[AuditDescent.lean](lean/AuditDescent.lean) requests 43 axiom reports. The independent Python checks use rational arithmetic for the ten cases, 2,016 tests of the finite proposition on 504 polynomials, and 2,235 signed power pairs for the reciprocal substitutions.

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
