# Divisors and integer parts of algebraic powers

[Paper 53](../papers/divisors-and-integer-parts.pdf) · [TeX](../papers/divisors-and-integer-parts.tex) · [GaussianPullback](../lean/GaussianPullback.lean) · [FloorGcd](../lean/FloorGcd.lean) · [floor_gcd.py](../scripts/floor_gcd.py)

## Common factors

Take distinct real algebraic $\alpha_i>1$, none an algebraic integer.
Let $x_i$ be any integers with
$\log(1+|\alpha_i^n-x_i|)=o(n)$. For nonzero coprime
$P,Q\in\mathbf Z[\mathbf X]$ the values are eventually nonzero and
$$
  \log\gcd(P(\mathbf x),Q(\mathbf x))=o(n).
$$
The same conclusion holds when $Q(\mathbf x)$ is replaced by a
nonzero integer that is a bounded sum of algebraic powers of fixed
bases with exponents $O(n)$.

For instance if $x=\lfloor(3/2)^n\rfloor$, $y=\lfloor(9/4)^n\rfloor$
and $F_n=1+169\cdot29^{2n}$, then both $\gcd(x,y)$ and
$\gcd(x^2+y^2+1,F_n)$ are $\exp(o(n))$.

## A restriction on every large benchmark divisor

Work in a **fixed** number field and fix a finite set $S$ of places
including all infinite places. For a nonzero term $a$, put
$b_S(a)=\sum_{v\notin S}|\log|a|_v|$ with normalized absolute values.
Let $x_i$ be a fixed number of integers within $\exp(o(n))$ of
bounded sums of terms with logarithmic height $O(n)$ and
$b_S=o(n)$. There is no independence or nonintegrality assumption
on these centers.

Suppose $D$ divides $F_n$ and is the value of a bounded-degree
rational function of the $x_i$. Its coefficients may themselves be
bounded sums of terms with $b_S=o(n)$, even of unbounded height at
places in $S$. Then
$$
  \log\min(D,F_n/D)=o(n)\qquad(D>0).
$$
In particular no $p$ with $p^2\mid F_n$ and $\log p\gg n$
can have such a representation. Taking $x_1=p$ also rules out
approximation to absolute error $\exp(o(n))$ by any of the
allowed centers. No primality is needed.

## Why the conclusion survives rounding

[Note 148](148-polynomials-at-fractional-powers.md) selects independent
integer variables over a Laurent polynomial ring of the controlled terms.
Theorem 6 in the paper shows that the normalized outside denominator
of a reduced fraction equals the full weight of its polynomial
denominator. The key estimate is a codimension bound for multiples
of two coprime polynomials inside the translated spaces. The proof
then removes all integer variables from a factorization of $F_n$
and descends it to a rational polynomial in one power of 29.

Lean proves irreducibility over $\mathbf Q$ of
$1+(13\cdot29^r)^2 Z^{2e}$ for **every** $e>0$ and $r\ge0$.
It also checks the mixed box bound, the local denominator identity
and the final rank comparison. The script checks 5,022 boundary
counts, 240 translated ideals and the two sample gcds through
$n=600$. The Subspace Theorem and the sequence field argument
are written proofs.

Allowing an unrestricted moving square root of the cofactor would
leave the fixed field assumption. The result does not settle the
benchmark or integer abc.
