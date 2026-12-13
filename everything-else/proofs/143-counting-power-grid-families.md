# Bounding the number of families on a power grid

[Paper 47](../papers/counting-power-grid-families.pdf) · [TeX](../papers/counting-power-grid-families.tex) · [GridFamilies](../lean/GridFamilies.lean) · [grid_families.py](../scripts/grid_families.py)

## A bound on the number of families

Let $P$ be a rational Laurent polynomial in $r$ variables and a monic polynomial of positive degree in $Y$. By Theorems 1 and 9 there is a computable $B(P)$ with the following property for **every** integer $q\ge2$. The rational solutions of $P(q^{\mathbf u},y)=0$, $\mathbf u\in\mathbf Z^r$, are a union of at most $B(P)$ families
$$
  \mathbf u=\mathbf b+A\mathbf v,\qquad
  y=R(q^{\mathbf v}),\qquad \mathbf v\in\mathbf Z^h.
$$
Here $A$ is a full column rank integer matrix and $R$ is a rational Laurent polynomial. Its exponents and the entries of $A$ are bounded in absolute value by $B(P)$. A rank-zero family gives a single solution. The matrices, translations and polynomials can vary with $q$. There is **no claim of an effective bound on translations** or an algorithm here for finding all the solutions.

[Paper 43](../papers/algebraic-grids.pdf) proves qualitative finiteness. To count the families, this paper tests pairs of exponent vectors in a common system of coordinates. A finite list of tests either rules out a pair of marked roots or transports the labels to the same endpoint. The latter case extends a pair to a family satisfying a polynomial identity. The search for a finite cover works with integer linear conditions. Section 10 makes the construction uniform in the base.

## What this gives for the benchmark

Fix $F_n=1+169\cdot29^{2n}$, $k,L\ge1$. Consider a nonzero equation of degree at most $k$ in one unknown with integer coefficients, each a sum of at most $L$ signed nonnegative powers of 29. The equation and all the digit positions may vary with $n$.

* If a positive $D\mid F_n$ satisfies such an equation, then outside a computably bounded number of indices
$$
 \log_{29}\min(D,F_n/D)\le C n^{1-1/L},\qquad
 C=2L+2(1+(k+1)L(4k+(k+1)L+1))+4 .
$$
* For positive $m,p$ with $mp^2=F_n$, an equation on $p$ bounds $\log_{29}p$ by the same expression. An equation on $m$ bounds $2\log_{29}p$ by it. This uses Corollary 7 with its additional power condition. The estimate for the smaller factor alone would allow small $m$.
* More generally, if $F_n H$ is a square and $H$ is an integer satisfying such an equation with leading coefficient $B$, then $F_n\mid BH$ outside a computably bounded number of indices, with no bound on $H$. See Corollary 6.

Consequently, a benchmark solution with $p^4\ge29^{3n}$ can satisfy an equation of either kind at only a computably bounded number of indices for fixed $k,L$. This does not locate the last exceptional index. No such equation is known for an unrestricted benchmark sequence.

## Checks

The Lean file verifies permutation identities, root interpolation at a marked label and factor removal and specialization lemmas. The Python script checks the finite identities, including cyclic expansion with negative shifts. The counting theorems and their applications are written proofs.
