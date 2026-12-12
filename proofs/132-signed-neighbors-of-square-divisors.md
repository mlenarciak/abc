# Common divisors of signed neighbors of square divisors

[Paper 36](../papers/signed-neighbors-of-square-divisors.pdf) · [TeX](../papers/signed-neighbors-of-square-divisors.tex) · [Pell descent](../lean/PellQuotient.lean) · [Lean proof](../lean/NeighborOrders.lean) · [Arithmetic checks](../scripts/neighbor_orders.py)

For $n\ge1$ put $x=29^n$ and $F_n=1+169x^2$. Suppose $F_n=mp^2$ with $p\ge2$ an integer, possibly composite. For every $Q=13^a29^j>1$ with $0\le a\le2$, $0\le j\le2n$ and either choice of each sign $\epsilon,\sigma\in\{1,-1\}$, put

$$
t=\frac{p-\epsilon}{\gcd(p-\epsilon,Q-\sigma)}.
$$

Then $p\le10^4 mt^4$. At the benchmark size $p^4\ge x^3$ this gives

$$
x\le(170\cdot10^4)^4 t^{16}.
$$

In particular, for any divisor $d>1$ of $p-\epsilon$ with $(p-\epsilon)/d<(170\cdot10^4)^{-1/4}x^{1/16}$, none of the indicated $Q$ is $1$ or $-1$ modulo $d$. When $29$ is a unit modulo $d$, its order exceeds $2n$. This restriction alone allows infinitely many indices $n$ in principle. A proof of benchmark finiteness would have to address the possibility that all the indices $t$ are large.

## The exceptional cofactor

Write $QY=169x^2$. Section 2 constructs a multiple of the shared power of $29$ that must vanish if $p>10^4 mt^4$. The ensuing identities force an integer to have twice its value odd. One step requires $m\ne1+Y$. Otherwise the quotient of $Y-(m-1)$ by the common divisor can be zero.

For $m=10$ and $Y=9$, take $X+p\sqrt{10}=(3+\sqrt{10})^r$ with odd $r\ge3$, and set $Q=X^2/9$. Then $mp^2=1+QY$ and $9(Q-1)=10(p-1)(p+1)$. Both indices for $\sigma=1$ divide $9$ while $p$ grows without bound. The benchmark excludes this degeneracy. If $m=1+Y$, reduction modulo $24$ makes $Y$ a square, contradicting minimality of the first coordinate in the negative Pell equation over $m$.

## Verification

The Lean theorem `PellQuotient.no_smaller_x` gives minimality directly over the integer $m$, using [the odd Lucas obstruction](../lean/GaussianPellTower.lean#L1092). The written proof uses the argument in [Note 12](12-supported-pell-units.md). The Lean theorems `NeighborOrders.neighbor_bound` and `NeighborOrders.benchmark_index` prove the bounds in integer form with any common divisor. The Python check exercises the signed identities on actual square divisors, tests a separate family of large squares and exhibits failures when the cofactor condition is dropped.
