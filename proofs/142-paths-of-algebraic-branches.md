# Algebraic equations at a common place

[Paper 46](../papers/paths-of-algebraic-branches.pdf) · [TeX](../papers/paths-of-algebraic-branches.tex) · [Lean lemmas](../lean/CornerPaths.lean) · [Exact checks](../scripts/corner_paths.py)

## Two tests for a large square divisor

Fix a finite set of primes $\mathcal P$. Put $F_n=1+169\cdot29^{2n}$ and write $mp^2=F_n$ with $m,p$ positive integers. Primality of $p$ is unnecessary.

**Theorem 8.** Suppose a positive divisor $D$ of $F_n$ is a quotient of two sums of at most $L$ signed rational $\mathcal P$-units each. The terms may contain any integer powers of the primes in $\mathcal P$. For fixed $L$,

$$
 \log\min(D,F_n/D)=o(n).
$$

For $D=p$ this forces $\log p=o(n)$, ruling out $p^4\ge29^{3n}$ for sufficiently large $n$. For $D=m$ alone it still allows a small cofactor. [Paper 44](../papers/sparse-divisors.pdf) gives an effective bound when the only prime is 29.

**Theorem 10.** Let $G(\mathbf U,Y)$ be an integer polynomial of positive degree in $Y$ with leading coefficient $c$, discriminant $\Delta$ in $Y$ and constant term $G_0$. Take positive integers $U_i$ supported on $\mathcal P$, with $n,\min_i U_i\to\infty$ at arbitrary relative rates. A polynomial has a greatest exponent if one exponent in its support is coordinatewise at least every other one.

* If $\Delta$ has a greatest exponent, $c(\mathbf U)\ne0$ and $G(\mathbf U,D)=0$ for a divisor $D>0$ of $F_n$, the same estimate holds.
* If $c,\Delta,G_0$ each have a greatest exponent and $G(\mathbf U,H)=0$ for $H$ a nonzero integer with $F_nH$ square, then $F_n\mid c(\mathbf U)H$ eventually. If $29\notin\mathcal P$, the solutions stop.
* In particular, if $G(\mathbf U,m)=0$ under the second set of hypotheses, then $p^2\mid c(\mathbf U)$ eventually and $\log p=o(n)$. For example, $P(m)=A(\mathbf U)$ with $P$ a fixed nonconstant integer polynomial and $A$ a nonconstant integer polynomial having a greatest exponent forces $p^2$ to divide the fixed leading coefficient of $P$.

Neither this argument nor the general specialization theorem below gives an effective threshold. [Note 00](00-effective-abc.md) gives an effective benchmark threshold by another method.

## Why the hypotheses differ

For Theorem 8, group terms by prime powers and choose parameters so that each fixed nontrivial monomial has height comparable to its largest participating parameter. A Subspace Theorem argument removes parameters of logarithmic size much larger than $n$. The represented divisor has the form $P/Q$ with coprime polynomials. The polynomial for $F_n$ stays irreducible by Eisenstein over the Gaussian integers. If it does not divide $P$, then $D$ divides the values of the coprime pair $P,FQ$. If it does divide $P$, the complementary divisor divides the values of $Q,P$. Apply [Levin–Wang, Theorem 1.13(a)](https://www.degruyterbrill.com/document/doi/10.1515/crelle-2019-0033/pdf#page=6) outside the fixed prime set, and the Subspace Theorem at each fixed prime.

For Theorem 10 the extra step is to turn an algebraic root into a rational function. Taking projective roots allows $c$ to vanish on the parameter space in the first assertion. For the square condition, set $F=1+169U_0^2$ with $U_0=29^n$ and $d=\deg_Y G$. The discriminant of the equation for $T=\sqrt{F H}$ is

$$
 \operatorname{disc}_T\big(F^dG(\mathbf U,T^2/F)\big)
   =(-4)^d c F^{d(2d-1)}G_0\Delta^2 .
$$

This explains where the other two hypotheses enter. On a substitution giving a rational function for $T$, both $cT$ and $B=cT^2/F$ are integer polynomials by integral closure. Now $(cT)^2=F cB$ and irreducibility forces $F$ to divide $c$ or $B$.

## The common place

Theorem 1 treats tuples $\mathbf x$ over a number field approaching zero at one place $w$. Each coordinate has negligible logarithmic contribution outside a fixed set of places and has height comparable to its own rate $s_i$ of decay at $w$. Every fixed nontrivial character $\mathbf x^{\mathbf a}$ must have height bounded below by a positive multiple of $\max_{a_i\ne0}s_i$. Under these conditions, a monic irreducible polynomial of degree at least two in $Y$ whose roots are formal power series at zero has a rational root over the base field at only finitely many terms.

[Corvaja–Zannier, Theorem 1](https://www.numdam.org/article/ASENS_2005_4_38_1_76_0.pdf#page=3) handles general convergent series under a bound involving the slowest decay. Here the rates may be arbitrarily far apart. For instance, Corollary 7 gives finiteness of positive pairs $(a,b)$ such that $(2^a-1)(3^b-1)$ is a square.

The proof follows a root through partial evaluations from one scale to the next. A Galois conjugate starts and ends at the same label, so it cannot change that label at exactly one step. The missing tuple saves a factor at every copy of the interpolation problem. A simultaneous second-moment bound controls the denominators at the other places. For the final index argument see [Paper 43, Section 2](../papers/algebraic-grids.pdf#page=2).

## Verification scope

Lean checks the missing tuple and strict count for arbitrary permitted permutations, the variance inequality, the signed local estimate, the sum of the centers and the divisor alternatives. The script checks mixed derivatives of a cubic with Galois group $S_3$ at both ends through total order five, 5,985 simplex points, 140 discriminants and 124 divisor alternatives. The Diophantine theorems are written arguments.
