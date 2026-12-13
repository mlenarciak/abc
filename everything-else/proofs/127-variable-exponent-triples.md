# Counting primitive triples with variable bases and exponents

Let $\mathcal A(U,T_0)$ be the set of ordered positive integer triples $a+b=c$ with $\gcd(a,b)=1$,
$$
    \log\operatorname{rad}(abc)\le U,\qquad \log\log c\ge T_0 .
$$
Put $Y=\sqrt{U\log U}$ for $U>1$. The [paper](../papers/variable-exponent-triples.pdf) and [TeX source](../papers/variable-exponent-triples.tex) give a written proof for independent review of the following estimate. For some absolute $C$ and large $U$,
$$
  \log(2+\#\mathcal A(U,CY))\ll U^{5/6}(\log U)^{1/6}.
$$

This saves a power of $U$ in the logarithm of the count. The cutoff is a fixed multiple of $Y$. The estimate permits isolated exceptions, even infinitely many as $U$ varies. It gives no upper bound for the largest individual height.

## Independently varying bases and exponents

Theorem 2 gives an explicit estimate unrelated to the prime factorization of the bases. Write
$$
     t=(z,u,v),\quad z\in\mathbb Z_{>0}^n,\quad u,v\in\mathbb Z^n,\qquad
                  z^u=a/c,\qquad z^v=b/c .
$$
Use $N=3n$, bounds $|t_i|\le\exp L_i$ with $L_i\ge2$ and
$$
     r=\binom{N+3}3+3,\qquad T=\left\lceil r(64N)^N\prod_i L_i\right\rceil .
$$
The number of **distinct primitive triples** with $\log c>2^{16}rNT$ is at most $T^{32N^2}$. The theorem counts triples even when there are many presentations of the same pair of ratios.

* Section 2 replaces the two monomials by Taylor expansions in which the bases have been divided by their values at the center. Reduction modulo a suitable prime detects a nonzero term of bounded degree. A local rank estimate gives an integer polynomial in the free coordinates.
* Section 3 differentiates with respect to the center when the two columns of Taylor coefficients lose rank. The generalized Wronskian argument reduces the problem to functions of degree at most three in the second point. Taking residues fixes the exponents up to products of the bases which are constant.
* Section 4 restricts **both** points to each exceptional component. The ambient Taylor coefficients still control the relevant ratios at singular points. The constant products contribute vectors in dimension at most $2n$. The key separation is elementary. If two distinct primitive triples give pairs $(a/c,b/c)$ related by positive rational multipliers $p/q,w/z$ in lowest terms, each denominator $c$ divides $pz-wq\ne0$. Section 6 works through the triples $(4,3,7)$ and $(8,5,13)$.

## Returning to the radical

By [Paper 29, Theorem 2](../papers/counting-large-triples.pdf), a given prime can occur to exponent $\ge\exp(KY)$ on very few triples above the height cutoff. With more than $d=\lfloor(U/Y)^{1/3}\rfloor$ such primes, one is at most $\exp(U/(d+1))$. This gives the first count by summation.

For at most $d$ such primes use them as bases, with the three residual parts as three further bases. Only these last three need large logarithmic bounds. Thus $\log T\ll Y$ and the new estimate costs $O(d^2 Y)$ in the logarithm. The two counts balance at $U^{2/3}Y^{1/3}$.

## Verification

[CenteredJets.lean](../lean/CenteredJets.lean) proves the derivative rank lemma over a field with a family of derivations. It also checks the two differentiation identities, the affine slope and ratio steps, the reduced denominator argument and the box inequalities. [Arithmetic tests](../scripts/centered_jets.py) check 240 lifted Taylor evaluations, 4,851 truncated congruences, 732 weighted boxes, 339,306 primitive denominator separations, 6,480 dependent-base examples and the explicit size budgets. The local analysis, geometric descent and final count remain written mathematics.
