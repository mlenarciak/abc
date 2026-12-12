# Divisors with sparse numerators and denominators

[Paper 44](../papers/sparse-divisors.pdf) · [TeX](../papers/sparse-divisors.tex) · [Lean lemmas](../lean/SparsePowerSaving.lean) · [Arithmetic checks](../scripts/sparse_power_saving.py)

Write $q=29$, $F_n=1+169q^{2n}$ for $n\ge1$, and $w(A)$ for the least number of signed nonnegative powers of $q$ summing to $A$. Repetition is allowed.

## Effective results

Let $D$ be a positive divisor of $F_n$, written as $A/B$ with $w(A),w(B)\le L$. There is no bound on the digit positions, the common factors of $A,B$ or the growth of $L$. Theorem 1 gives

$$
 \log_q\min(D,F_n/D)
 \le (4+24/L)L^{2/L}n^{1-1/L}\le 32n^{1-1/L}.
$$

With at most **two** signed powers in each sum, the exact list of possible divisors is $1,2$.

For $mp^2=F_n$, we can take $D=p$ because $p\le F_n/p$, including composite $p$. At $p^4\ge q^{3n}$, every quotient representation of $p$ satisfies

$$
 \max(w(A),w(B))\ge \frac{\log n}{\log(128/3)},\qquad
 \max(w(A),w(B))\ge \left(\frac1{\log(16/3)}-o(1)\right)\log n.
$$

Taking $D=m$ bounds $\min(\log_q m,2\log_q p)$. If $m$ is small the effective estimate permits a large $p$.

## How the bound works

* Cutting the equation $A=DB$ at large exponent gaps gives two shorter sums with the same ratio and a common width at most $(2L-1)(\log_q D+\log_q(2L))$.
* For each sum separately, simultaneous approximation of the exponents produces an integer $h$ and $n=ht+v$. The sum becomes a polynomial value at $q^t$ with coefficients in $\mathbf Z[1/q]$. The irreducible polynomial $C(T)=1+169q^{2v}T^{2h}$ takes the value $F_n$ at that point.
* Strip the powers of $C$ and take a nonzero resultant. The real and $q$-adic norms cancel the contribution from $q^{2v}$ in the leading coefficient. Lemma 3 bounds the gcd with $F_n$ after removing all whole factors of $F_n$ from the sum.
* Depending on the two multiplicities, either $D$ divides the remaining numerator or $F_n/D$ divides the remaining denominator. The two compressions can have different $h,t,v$ because their distinguished polynomials both evaluate to $F_n$.

## Higher-degree equations

Suppose either $p$ or $m$ is a root of a nonzero integer polynomial of degree at most $k$ whose coefficients have signed count at most $L$. For **fixed** $k,L$, Theorem 4 gives

$$
 \log_q p\le(4+2\log_q L+\log_q169)n^{1-1/L}
$$

for all sufficiently large $n$. This part uses [Paper 43, Corollary 9](../papers/algebraic-grids.pdf#page=13) and gives no general effective starting point. For $L\le2$ the stronger bound $\log_q p=O_k(1)$ follows. It is effective for equations on $p$.

**Proposition 5.** For $L\le3$, equations on $p$ have an effective threshold. For equations on $m$, the index $n$ itself is effectively bounded in terms of $k$. Here $m$ is even, so a nonzero multiple of $m$ using at most three signed powers must use two. The argument bounds $m$ and then uses [Paper 36, Lemma 3](../papers/signed-neighbors-of-square-divisors.pdf) and [the Lean minimality theorem](../lean/PellQuotient.lean) to bound $n$. In particular $w(m)>3$ for every $n\ge1$. Unrestricted square divisors remain outside the conclusion.

## Verification scope

Lean checks the five possible exponent pairs and nonvanishing of every residue in the two-term divisor table, the factor-removal implications, the exponent compression identity and several inequalities. The Python script checks 500 compressions, 64 exact determinant examples, 100 common-factor tests and all 38 terminal residues, including the minima in the table. The height estimates and the main theorems are written arguments.
