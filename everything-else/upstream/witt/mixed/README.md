# Mixed degree bounds for inverse Witt units

[Paper](../../../papers/mixed-witt-degrees.pdf) · [TeX](../../../papers/mixed-witt-degrees.tex) · [Exchange theorem](lean/WittExchangePrice.lean) · [Four-slot Lean entry](lean/WittFineSharp.lean) · [All-length bound](lean/InverseWittMixedBound.lean) · [Axiom reports](VERIFICATION.txt)

Let $Q(Z)=R(T)$ where $Z+T+pZT=0$ on ordinary Witt coordinates over an infinite field of prime characteristic $p$. Give position $i$ weight $p^i$ and use $n,m$ as the weighted degree bounds. Let $a$ be the greatest exponent in the support of $Q$, comparing first in the highest position, then one position below, and so on. Write

$$
w(a)=\sum_i p^i a_i,\qquad A(a)=\sum_i (i+1)p^i a_i.
$$

For all lengths the inverse has the same leading tuple. The joint degree inequality $n+m\ge w(a)+A(a)$ is valid for every such pair if there is no smaller tuple $e$ and integer $t\ge0$ with

$$
A(e)=A(a)+p^2t,\qquad w(e)+p^2t\le w(a).
$$

A solution with $t=0$ is called a collision. A collision always gives a two-term counterexample. An exchange argument turns any solution into a collision for the following lengths.

| Characteristic | Lengths with an exact collision criterion |
| --- | --- |
| 2 | 1 through 6 |
| 3 | 1 through 5 |
| All other primes | 1 through 4 |

At length five in characteristic five, $a=(10,19,22,0,1)$ has no collision but the tuple $(0,0,0,10,0)$ works at $t=1$. The sum bound at this tuple is undecided by this test.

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

At all lengths the new comparison keeps a second residue modulo $p^2$. The paper also proves a sufficient carry condition on any number of leading slots, with unrestricted lower terms. This includes unconditional bounds for the top two slots and a sharp threshold at the third. The explicit four-slot classification concerns indices 0 through 3. The extended collision theorem also uses the full leading tuple. These are local results with no new global integer $abc$ height bound on their own.

## Lean proof

The build reads nine [base modules](../frontier/lean) directly and adds 19 modules in `ABCHeight.InverseWitt.Mixed` and its `Fine` and `Exchange` namespaces.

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
| [Triangular inverse](lean/WittExchangeInverse.lean) | inverse_bound, leading_preserved |
| [Elementary exchanges](lean/WittExchangeStep.lean) | trade, bottom_exchange |
| [Iteration](lean/WittExchangeDown.lean) | drop_one, descend |
| [Exact criterion](lean/WittExchangePrice.lean) | universal_of_no_rival, universal_iff_no_collision |

A clean temporary build and both kernel replays succeeded with Lean 4.34.1. The 42 axiom reports list only the standard axioms.

## Independent tests

The Python checkers use no precomputed Lean data. They test degree bounds by ghost inversion and exact row reduction over the prime field. The four-slot checker also compares the formula to exhaustive collision search in each finite range, including the residue example in characteristic seven.

The four-slot run checked 327,685 tuples by exhaustive collision search and 37,353 by exact opposite degree elimination. It found 601 tuples where the four-slot criterion proved the joint degree inequality despite failure of the simpler carry test.

The exchange checker tested both collision and shifted inequalities on 345,858 tuples, including 97,077 where a positive shift was possible. It independently enumerated all shifted candidates for the five-slot characteristic-five example.

## Verify

Use the [pinned Mathlib checkout](../README.md#verify) in the same shell. Run the following in this directory.

```bash
set -euo pipefail
python3 -B lean/check.py --sources
python3 -B check_mixed.py | diff -u check_mixed.txt -
python3 -B check_four.py | diff -u check_four.txt -
python3 -B check_exchange.py | diff -u check_exchange.txt -
python3 -B lean/check.py --mathlib "$work/mathlib4" --fresh
```

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
