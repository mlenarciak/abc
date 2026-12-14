# Mixed degree bounds for inverse Witt units

[Paper](../../../papers/mixed-witt-degrees.pdf) · [TeX](../../../papers/mixed-witt-degrees.tex) · [Main bounds](lean/InverseWittMixedBound.lean) · [Sharp threshold](lean/InverseWittMixedSharp.lean) · [Axiom reports](VERIFICATION.txt)

Let $Q(Z)=R(T)$ where $Z+T+pZT=0$ in length $h+1$ Witt vectors over an infinite field of prime characteristic $p$. Give position $i$ weight $p^i$ and use $n,m$ as upper bounds for the weighted degrees. Let $a$ be the exponent of the greatest monomial of $Q$, comparing first in position $h$, then in $h-1$, and so on. Retain the positions $i\ge j$ of $a$ and set all earlier positions to zero to form $z$.

For every $k$ with $z_k>0$, check that

$$
\sum_{t<k} p^t \left\lfloor \frac{\sum_{i<t} p^i z_i}{p^t}\right\rfloor < p^k.
$$

When all tests pass, the two charts satisfy

$$
\min(n,m)\ge\sum_i p^i z_i,\qquad
n+m\ge\sum_i(i+2)p^i z_i.
$$

The test always passes for the two highest slots. For the three highest slots and positive last exponent the bound holds uniformly exactly when $a_{h-2}<p^2$. No restriction is needed on the lower terms. For longer tuples the carry test is sufficient. The last page gives a four-slot example where the test fails and the bound still holds. The results are local and do not give a new integer $abc$ height bound on their own.

## Lean proof

The namespace is ABCHeight.InverseWitt.Mixed. The nine modules listed below add mixed bounds to the nine modules for the degree region of inverse Witt units. The checker reads the [nine base modules](../frontier/lean) directly. The entire local import closure consists of 18 files.

| Module | Key statements |
| --- | --- |
| [Lexicographic order](lean/InverseWittMixedLex.lean) | Bound.translate |
| [Plane witness](lean/InverseWittMixed.lean) | witness, leading |
| [Capacity](lean/InverseWittMixedCapacity.lean) | dominance_iff_cuts |
| [Digits](lean/InverseWittMixedDigits.lean) | cuts_iff_carries, triple_cuts_iff |
| [Principal action](lean/InverseWittMixedAction.lean) | coeff_act_mono |
| [Highest positions](lean/InverseWittMixedPrefix.lean) | act_detects |
| [Mixed bounds](lean/InverseWittMixedBound.lean) | prefix_bound, pair, three |
| [Reversed leading coefficient](lean/InverseWittMixedReversal.lean) | opposite_monomial, Reverses.drop |
| [Sharpness](lean/InverseWittMixedSharp.lean) | collision_witness, triple_universal_iff |

A clean temporary build and fresh kernel replay succeeded with Lean 4.34.1. The 24 axiom reports list only the standard axioms.

## Independent tests

The [Python checker](check_mixed.py) recomputes inverse Witt polynomials by ghost inversion modulo successive powers of $p$. At each chart bound $n$, it orders the columns by leading tuple. Exact elimination over the prime field produces the least possible opposite degree for each such tuple. The checked cases cover characteristics 2, 3 and 5, with 27,516 column tests, 96,860 prefix bounds and 249 forced drops. The explicit numerical examples in the paper are checked separately.

## Verify

Use the [pinned Mathlib checkout](../README.md#verify) in the same shell. Run the following in this directory.

```bash
set -euo pipefail
python3 -B lean/check.py --sources
python3 -B check_mixed.py | diff -u check_mixed.txt -
python3 -B lean/check.py --mathlib "$work/mathlib4" --fresh
```

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
