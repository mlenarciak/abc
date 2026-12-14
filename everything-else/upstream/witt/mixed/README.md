# Mixed degree bounds for inverse Witt units

[Paper](../../../papers/mixed-witt-degrees.pdf) · [TeX](../../../papers/mixed-witt-degrees.tex) · [Four-slot Lean entry](lean/WittFineSharp.lean) · [All-length bound](lean/InverseWittMixedBound.lean) · [Axiom reports](VERIFICATION.txt)

Let $Q(Z)=R(T)$ where $Z+T+pZT=0$ on ordinary Witt coordinates over an infinite field of prime characteristic $p$. Give position $i$ weight $p^i$ and use $n,m$ as the weighted degree bounds. Let $a$ be the greatest exponent in the support of $Q$, comparing first in the highest position, then one position below, and so on. Write

$$
w(a)=\sum_i p^i a_i,\qquad A(a)=\sum_i (i+1)p^i a_i.
$$

At length four, $a=(r,s,c,b)$, written from lowest to highest slot. The two bounds

$$
\min(n,m)\ge w(a),\qquad n+m\ge w(a)+A(a)
$$

hold for every such pair with leading tuple $a$ exactly when

$$
(c=0\text{ or }r<p^2)
\quad\text{and}\quad
(b=0\text{ or }r+2ps+3p^2\lfloor r/p^2\rfloor<2p^3).
$$

Equivalently, no smaller exponent $f$ has $w(f)\le w(a)$ and $A(f)=A(a)$. Each failed condition has a two-term counterexample. At $(p,a)=(3,(6,8,0,1))$ the colliding exponent $(0,0,6,0)$ has strictly smaller weight, so restricting to equal weights would miss this case.

At all lengths the new comparison keeps a second residue modulo $p^2$. The paper also proves a sufficient carry condition on any number of leading slots, with unrestricted lower terms. This includes unconditional bounds for the top two slots and a sharp threshold at the third. The four-slot classification above concerns indices 0 through 3. No equivalence is asserted for longer tuples. These are local results with no new global integer $abc$ height bound on their own.

## Lean proof

The build uses 24 modules. It reads nine [base modules](../frontier/lean) directly and adds the mixed bounds and the four-slot proof in `ABCHeight.InverseWitt.Mixed` and its `Fine` namespace.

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
| [Witt coordinates](lean/WittFineB.lean) | extra_B, tone_B |
| [Index residues](lean/WittFineChart.lean) | energy_mod, chart_selectA |
| [Interpolation](lean/WittFineOpposite.lean) | small_graded, opposite_select |
| [Finer witness](lean/WittFineWitness.lean) | witness_mod_sq |
| [Degree bounds](lean/WittFineFour.lean) | Test4.strict, Test4.universal |
| [Sharpness](lean/WittFineSharp.lean) | fails_collide, four_iff, four_no_collision |

A clean temporary build and fresh kernel replay succeeded with Lean 4.34.1. The 34 axiom reports list only the standard axioms.

## Independent tests

The Python checkers use no precomputed Lean data. They test degree bounds by ghost inversion and exact row reduction over the prime field. The four-slot checker also compares the formula to exhaustive collision search in each finite range, including the residue example in characteristic seven.

The four-slot run checked 327,685 tuples by exhaustive collision search and 37,353 by exact opposite degree elimination. It found 601 tuples where the four-slot criterion proved the full bound despite failure of the simpler carry test.

## Verify

Use the [pinned Mathlib checkout](../README.md#verify) in the same shell. Run the following in this directory.

```bash
set -euo pipefail
python3 -B lean/check.py --sources
python3 -B check_mixed.py | diff -u check_mixed.txt -
python3 -B check_four.py | diff -u check_four.txt -
python3 -B lean/check.py --mathlib "$work/mathlib4" --fresh
```

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
