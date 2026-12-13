# Algebraic equations on a grid of powers

[Paper 43](../papers/algebraic-grids.pdf) · [TeX](../papers/algebraic-grids.tex) · [Lean lemmas](../lean/MultiscaleTransport.lean) · [Successive projections](../scripts/multiscale_transport.py) · [Cubic derivatives](../scripts/algebraic_transport_jets.py)

## What the proof gives

Let $q$ have infinite multiplicative order in a number field $K$. Write $q^{\mathbf n}=(q^{n_1},\ldots,q^{n_r})$. For a polynomial $F(\mathbf X,Y)$ monic in $Y$ with Laurent polynomial coefficients over $K$, Theorem 1 describes **all** pairs $\mathbf n\in\mathbf Z^r$, $y\in K$ with $F(q^{\mathbf n},y)=0$. They form a finite union of families

$$
 \mathbf n=\mathbf c+M\mathbf u,\qquad
 y=A(q^{\mathbf u}),\qquad \mathbf u\in\mathbf Z^s .
$$

Here $\mathbf c$ and $M$ are integral, $M$ has column rank $s$ and $A$ is a Laurent polynomial over $K$. Each family satisfies an identity $F(q^{\mathbf c}\mathbf T^M,A(\mathbf T))=0$. Rank zero allows isolated pairs. The argument does not give an algorithm for finding the families.

Taking a nonconstant polynomial $P$ and fixed coefficients $a_i$, this describes solutions to $P(y)=\sum a_i q^{n_i}$. For an integer base and rational data, nonnegative exponents and integer roots impose only finite unions of systems of linear inequalities and congruences on the parameters. This treats the polynomial question discussed by [Fuchs, Mantova and Zannier on p. 3](https://arxiv.org/pdf/1412.4548#page=3). It concerns a cyclic group of inputs. General groups of $S$-units and the general linear recurrences in [Corvaja, Ghioca, Scanlon and Zannier, Theorem 1.4](https://math.berkeley.edu/~scanlon/papers/full-DML_p.pdf#page=4) lie outside this statement.

## Digits and the benchmark

For a fixed integer $q\ge2$ write $w_q(a)$ for the minimum number of signed nonnegative powers of $q$ summing to an integer $a$. Repetitions are permitted.

* **Corollary 7.** At fixed degree, a bound on $w_q$ of every coefficient of a monic integer polynomial gives a uniform bound on $w_q$ of every integer root. For a nonmonic equation this can fail. The root of $2Y-(3^n-1)$ has signed ternary count $n$.
* **Corollary 8.** Write $F_n=1+169\cdot29^{2n}$. Fix a monic Laurent equation over $\mathbf Z[1/29]$ and a positive integer $b$. If $bH$ is a root on the grid of powers of 29, $H\in\mathbf Z$ and $F_n H$ is a square, then $F_n\mid bH$ for all sufficiently large $n$. Thus if $mp^2=F_n$ and $bm$ is such a root, $p^2\mid b$ eventually.
* **Corollary 9.** Fix $\delta>0$ and positive integers $k,L$. For $mp^2=F_n$ with $m,p$ positive integers and $p\ge29^{\delta n}$, neither $m$ nor $p$ can satisfy a nonzero integer polynomial equation of degree at most $k$ with $w_{29}$ of every coefficient at most $L$, once $n$ is sufficiently large. Here the leading coefficient can vary. The same applies to the squarefree part by taking the full square divisor.

The digit positions in the coefficients can vary without size restrictions. For instance, for fixed $k$ even the least possible number of signed terms in a denominator and numerator for $m^k$ tends to infinity along such solutions. This still permits cofactors of unrestricted complexity. It does not settle benchmark or integer abc.

## How the proof works

1. Choose coordinates where a fixed discriminant is a monomial times a unit. A power substitution gives convergent series for every root. Induction on the slower variables makes the powers of a selected root independent over the algebraic coefficients in those variables.
2. Combine several solutions at widely different heights. The number of available products of powers of roots grows exponentially in the number of copies. Their Taylor coefficients stay in one fixed number field. This gives room to impose simultaneous high-order vanishing at every place where $|q|_v>1$.
3. For each copy, evaluate one group of slower variables at a time in the matrix of powers of the roots. Expand the change of basis in the faster variables. Linear conditions remove an interval of terms at each truncation. An inverse matrix with bounded poles prevents the surviving sum from vanishing identically.
4. The derivatives at the chosen points lie in $K$ with a common bound for the powers of $q$ needed. The product formula forces exact vanishing. Eliminating the remaining algebraic functions gives a nonzero polynomial of small height with too high an order at the grid point. A weighted resultant argument rules this out.

Corollary 9 uses two further steps. Clearing the leading coefficient first expresses $p$ as a quotient of two bounded sums of powers of 29. Cutting at gaps wider than $2n$ reduces all relevant exponents to $O(n)$. Integrality then turns the geometric expansion of the quotient into an exact Laurent polynomial on the scale $n$. In the resulting identity $P_*^2M_*=1+169a_n^2\mathbf X^{2\gamma}$ the right side is squarefree. Hence $P_*$ is a monomial times a coefficient of small height. Since $29\nmid p$, this forces $\log p=o(n)$.

## What was checked

The main argument is a written proof for review. [PowerGrid.lean](../lean/PowerGrid.lean) proves the Sylvester permutation inequality used in Section 2. The new Lean module checks the matrix symmetry, survival under iterated projections given the required divisibilities, two exponent bounds, the squarefree and divisibility steps, the gap cut and the signed cost after clearing negative powers.

The first script tests two successive projections on cubic examples with 64 input columns and ranks 56 and 52. It checks 72 mixed derivatives. The second checks 1,512 coefficients and 90 terms with Laurent poles at bases $3$ and $5/2$. These are finite checks.
