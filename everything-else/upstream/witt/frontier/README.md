# The degree region for inverse Witt units

[Paper](../../../papers/inverse-witt-frontier.pdf) · [TeX](../../../papers/inverse-witt-frontier.tex) · [Lean entry](lean/InverseWittFrontier.lean) · [Axiom reports](VERIFICATION.txt)

For an infinite field of prime characteristic $p$, consider Witt tails $Z,T$ of length $h+1$ satisfying $Z+T+pZT=0$. Given a common polynomial $Q(Z)=R(T)$, bound its weighted degrees in the two charts by $n,m$, with weight $p^i$ on coordinate $i$. Require a monomial of $Q$ containing $Z_h$ with exponent $k$ and $Z_0$ with exponent congruent to $r$ modulo $p$, where $h,k\ge1$ and $0\le r<p$.

For $n,m\ge r$ put $H=p^{h-1}$, $N=\lfloor(n-r)/p\rfloor$ and $M=\lfloor(m-r)/p\rfloor$. Let $J$ be the greatest integer $j$ allowed by the two conditions

$$
p\nmid\binom Nj,\qquad \sum_{a=0}^{h-1}p^a\left\lfloor\frac{pj}{p^a}\right\rfloor < p^h.
$$

The exact existence criterion is

$$
n,m\ge r+p^h k,\qquad N+M\ge (h+2)Hk+J.
$$

The main formal statements are in the namespace `ABCHeight.InverseWitt`. The construction uses no hypotheses on the number of slots beyond $h\ge1$. This is a local theorem about weighted degrees. On its own it gives no global integer $abc$ height bound.

At $p=2$, $h=9$, $k=1$, $r=0$, $n=592$ the sum bound alone gives $m\ge 5040$. The digit maximum is $J=32$. It raises the minimum to **5104**, and the construction attains it.

## Try the digit test

[Download the offline calculator](witt-degrees.html) and open the saved HTML file in a browser. Enter the prime, last slot, exponent, residue and bounds. The graph shows the neighboring minima. The table shows how each digit contributes to $J$. You can save the calculation as a text file.

The calculator uses integer arithmetic. Run `node check-calculator.mjs` to compare it with [direct binomial enumeration](check-calculator.mjs) on 13,824 inputs and the three [worked examples](../region/tests/check_top.txt).

## How to inspect the proof

| Module | Key role |
| --- | --- |
| [Charts](lean/InverseWittCharts.lean) | Reciprocal identities, weights and homogeneous layers |
| [Leading](lean/InverseWittLeading.lean) | Choosing a leading face by two coefficient extractions |
| [Boundary](lean/InverseWittBoundary.lean) | Boundary coefficient, endpoints and residues |
| [Reversal](lean/InverseWittReversal.lean) | Degree estimates and principal-unit evaluation |
| [Scalar](lean/InverseWittScalar.lean) | Equalities in the two variables and the existence predicate `RegionPoint` |
| [Binomial](lean/InverseWittBinomial.lean) | Plane support and the single-coefficient test `Leading.coeff_gap` |
| [Construction](lean/InverseWittConstruction.lean) | Positive construction, scalar recursion and greedy digit maximum |
| [Translation](lean/InverseWittTranslation.lean) | Isolating a pure highest-power term by finite differences |
| [Frontier](lean/InverseWittFrontier.lean) | Two applications of `TopTerm.force_index` and the final statements |

The endpoint statements are `region_iff`, `frontier_iff`, `threshold_exists` and `minimum_iff`. All nine modules passed [fresh kernel replay](VERIFICATION.txt). The thirteen axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

## Verify

Use the [pinned Mathlib checkout from the parent guide](../README.md#verify). In the same shell, from this directory run

```sh
python3 -B lean/check.py --sources
python3 -B lean/check.py --mathlib "$work/mathlib4" --fresh
```

The checker needs only these nine modules and Mathlib. It runs in a clean directory with warnings as errors and automatic implicit binders disabled.

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
