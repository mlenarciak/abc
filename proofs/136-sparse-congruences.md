# Sparse congruences and approximation to square roots

[Paper 40](../papers/sparse-congruences.pdf) · [TeX](../papers/sparse-congruences.tex) · [Lean lemmas](../lean/SparseCongruences.lean) · [Exact checks](../scripts/sparse_congruences.py)

Let $x=29^n$ and $mp^2=1+169x^2$ with $p\ge x^{3/4}$, allowing composite $p$. All bounds are asymptotic along any sequence of such solutions. An integer sequence is **sparse** here if it is a bounded sum of $c_j29^{a_j}$ with $0\le a_j=O(n)$ and integer coefficients $|c_j|\le x^{o(1)}$. A sparse rational is a quotient of two such sequences with nonzero denominator.

## Distance from the cofactor

Write $\lambda_n=\log\sqrt m/\log x$. For every sparse rational $R$ we have

$$
             |\sqrt m-R|\ge x^{\lambda_n^2-o(1)}.
$$

In particular, suppose $\lambda_n\to\lambda>0$. For fixed $\epsilon>0$ the least number of nonzero base-29 digits among integers within $x^{\lambda^2-\epsilon}$ of $\sqrt m$ tends to infinity, with the minimum taken as infinity for an empty interval. This includes the floor and ceiling conclusion by choosing $0<\epsilon<\lambda^2$. If $\lambda_n\to0$, the bound allows distances of order one.

Theorem 2 gives the simultaneous estimate behind this. Put $E_v(p,T)=\log^+(|p|_v/|p-T|_v)$ at infinity and at $29$. For **independent choices** of the two sparse rational targets,

$$
 E_\infty(p,T_1)+E_{29}(p,T_2)
 \le \big(\lambda_n(1-\lambda_n)+o(1)\big)\log x.
$$

Taking $T_1=13x/R$ for $R$ close to $\sqrt m$ costs the exponent $\lambda_n(1-\lambda_n)$ out of $\lambda_n$, leaving $\lambda_n^2$.

## Several moduli

For fixed $h$ let $A_i,B_i,C_i$ be nonzero sparse integers. Assume $\prod_i |C_i|\le x^{1+o(1)}$ and

$$
 \gcd(A_i,B_i,C_i)\le x^{o(1)},\qquad
 \gcd(C_i,C_j,A_iB_j-A_jB_i)\le x^{o(1)}
       \quad(i\ne j).
$$

Then $\prod_i \gcd(A_i p-B_i,C_i)\le x^{1/2+o(1)}$, including the $29$-part. The exponent drops to $15/32$ if $\lambda_n$ tends to a limit outside $\{0,1/5,1/4\}$. These three values come from the only possible degree pairs in Section 5. Their occurrence for infinitely many solutions is open.

## Method and verification

We use [Paper 39, Lemmas 2 and 3](../papers/two-divisibilities.pdf) on finite-dimensional spaces of sequences. In the case with no algebraic relation, the interpolation space can be shifted separately at each place by truncating a geometric series in Laurent monomials. In the algebraic case, the linear coefficient of the minimal polynomial vanishes. This rules out a positive approximation exponent. An integer inequality for counts of roots in residue classes bounds the common divisors in this case.

Lean proves the scalar inequalities, the integer layer estimate, the equality and near-equality restrictions from the discriminant and the exponent comparison for the cofactor. The script tests 147,021 integer layers, 36 exact averages of support counts, 1,200 local expansions and 1,008 congruences. Both theorems are written and ineffective. They permit large square divisors with unrestricted cofactors.
