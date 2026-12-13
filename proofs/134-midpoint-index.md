# Rational residues at square divisors up to the midpoint

[Paper 38](../papers/midpoint-index.pdf) · [TeX](../papers/midpoint-index.tex) · [Lean proof](../lean/MidpointIndex.lean) · [Exact checks](../scripts/midpoint_index.py)

Put $U=13\cdot29^n$ and $mp^2=1+U^2$, with $n\ge1$ and $p\ge2$ an integer, possibly composite. Take $Q=13^i29^j$ with $0\le i\le2$ and $0\le j\le n$. This includes every divisor $Q\le U$ of $U^2$.

Let $a,c$ be positive integers, $b,d$ integers with $b\ne0$, $a,b$ not both even, $ap>b$ and $cQ\ne d$. Put

$$
A=\max(a,|b|,c,|d|),\qquad t=\frac{ap-b}{\gcd(ap-b,cQ-d)}.
$$

Then $p\le300000\,m A^5 t$ or $p\le250000\,A^{11}t^3$. Under $p^4\ge29^{3n}$ this gives

$$
   51\,000\,000\, A^5 t \ge p^{1/3}\ge 29^{n/4}.
$$

With $a=c=1$ and independent signs $b,d=\pm1$ this improves the index exponent of [Paper 36](../papers/signed-neighbors-of-square-divisors.pdf) from $1/16$ to $1/4$ for $j\le n$. Paper 36 also covers $n<j\le2n$. Both results leave the finiteness of exceptional primes open.

## Why the power increases

Write $D=(ap-b)/t$, $H=(cQ-d)/D$, $h=aH$, $T=ct$ and $J=bH-td$. Thus $hp=TQ+J$. If $D>200000mA^5$, reduction modulo $D$ gives a bound for $(cQ)^k$ whenever a bounded multiple of $U^2/Q^k$ is integral. For $3j\le2n$ we can take $k=3$ directly. Otherwise use $k=2$ and the integer $B=169Q^3/U^2$. The new step is the identity

$$
  (mT^3 B-169h^2TQ+338h^2J)p^2=T^3B+169(3hp-J)J^2.
$$

The right side is strictly positive in this case. Since the factor on the left is integral, comparing sizes gives the cubic bound.

## Verification

The Lean theorems `midpoint_identity`, `midpoint_bound` and `midpoint_benchmark` prove the identity, the two alternatives and the benchmark bound in integer form. They work with any positive common divisor. Equation (3) in the paper interprets the bound for all nonzero pairs satisfying a linear congruence.

The script checks 27,099 choices of divisors and coefficients, including six indices with composite square divisors. A separate set of 430 examples from negative Pell equations retains the integral ratios at $Q=U$ while allowing other prime support. Of these examples, 331 reach the large-$D$ case, with common divisors up to 77 digits. These controls do not assert the existence of a benchmark exception.
