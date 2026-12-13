# How much rank can a matrix lose?

[General result](../papers/exact-matrix-loss.pdf) · [Over the rationals](../papers/rational-matrix-exceptions.pdf) · [Lean result for finite lists](../upstream/choice/)

Suppose a matrix $T$ of rank $r$ has approximations of rank at most $d$ chosen from a finite list, one for each place of a number field. Use the Frobenius norm at infinity and the maximum entry norm at the finite places. Assume the error has mean log norm at most $-\sigma h$, that the two positive parts have means at most $10h$ each, and that $\sigma h>2\log 2$. The [precise hypotheses](../papers/exact-matrix-loss.tex) require nonzero errors.

Paper 00R gives a written proof that the supremum of $r/d$ over all number fields equals $1+20/\sigma$ except on two open intervals.

| Interval | Supremum | Endpoint |
| --- | --- | --- |
| $20<\sigma<\sigma_1$ | $2$ | $24.65245813<\sigma_1<24.65245814$ |
| $40<\sigma<\sigma_2$ | $3/2$ | $41.02422590<\sigma_2<41.02422591$ |

In both cases $\sigma_d=20d/(1-\log c_d/(2\log 2))$ with $c_1=3\sqrt3/4$ and $c_2=25\sqrt5/54$. As $h$ grows without bound, the limiting supremum is $1+20/\sigma$ for every fixed $\sigma$. Rational examples already attain this limit.

## What changes over the rationals?

In Paper 00S the first exceptional interval ends between $21.3412044608$ and $21.3412044609$. The sharp example comes from an integer matrix of determinant 62. The second endpoint lies between $40.0584663063$ and $40.05846639861$. The remaining finite maximum over matrices of order three has yet to be evaluated.

The [Lean proof](../upstream/choice/FiniteChoice.lean#L59-L69) treats the tensor estimate for finite lists. The matrix classification and rational endpoints are written proofs. These statements measure loss in a single approximation step. They do not give a lower bound for the cost of the full abc proof.

## Reproduce the arithmetic

From `everything-else/upstream/choice/checks`, run

```sh
python3 -B check_matrix_choice.py
python3 -B check_rational_endpoints.py
```

Compare [the general checks](../upstream/choice/checks/check_matrix_choice.txt) and [the rational checks](../upstream/choice/checks/check_rational_endpoints.txt).
