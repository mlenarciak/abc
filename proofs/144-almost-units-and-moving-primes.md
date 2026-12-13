# Divisors represented by sums of almost units

[Paper 48](../papers/almost-units-and-moving-primes.pdf) · [TeX](../papers/almost-units-and-moving-primes.tex) · [AlmostSparseUnits](../lean/AlmostSparseUnits.lean) · [SparseApproximation](../lean/SparseApproximation.lean) · [almost_sparse_units.py](../scripts/almost_sparse_units.py) · [sparse_approximation.py](../scripts/sparse_approximation.py)

## Terms with little support outside a fixed set

Let $S$ contain infinity and finitely many rational primes. A nonzero rational sequence $z$ is an almost unit here if the product of the parts of its reduced numerator and denominator outside $S$ has logarithm $o(n)$. Its size at the primes in $S$ is unrestricted. Write $F_n=1+169\cdot29^{2n}$.

**Theorem 1.** If a positive $D\mid F_n$ is a quotient of two sums of boundedly many almost units, then $\log\min(D,F_n/D)=o(n)$. In particular, if $D^2\mid F_n$, then $\log D=o(n)$. This extends [Paper 46](../papers/paths-of-algebraic-branches.pdf) by allowing the support outside $S$ to vary. It uses the Subspace Theorem and gives no effective cutoff.

**Theorem 6.** If $D^k m=F_n$ in positive integers and $D$ satisfies a nonzero polynomial of degree at most $d$ with coefficients that are sums of boundedly many almost units, every limit of $(\log_{29}D)/n$ belongs to
$$
  \left\{2h/l: 1\le l\le d,\ h\in\mathbf Z,\ 0\le kh\le l\right\}.
$$
For $k=2$, $d\le4$ and $D^4\ge29^{3n}$, only the slope one remains. This leaves $\log m=o(n)$. At that endpoint $mD^2=F_n$ itself is an admissible quadratic equation, so this conclusion alone cannot give finiteness.

## How the primes are distributed

After passage to a subsequence the normalized terms and $29^n$ generate a Laurent ring over a field of sequences of logarithmic height $o(n)$. Write $K$ for its fraction field. Theorem 10 distributes the prime factors outside $S$ of each irreducible Laurent polynomial among the places over that polynomial in any finite extension $L/K$ inside the extracted field of rational sequences. The fractions of the total logarithmic weight are $e_i f_i/[L:K]$, with $e_i$ the ramification index and $f_i$ the residue degree. Equation (4) also controls the valuations of other elements at those same primes.

For a **prime** $p=p_n$ with $\operatorname{ord}_p F_n=k$ and $(\log_{29}p)/n\to s>0$, its place over $F_n$ has
$$
   e_i\mid k,\qquad \frac{e_i f_i}{[L:K]}\ge\frac{ks}{2}.
$$
If $p\in L$, then $e_i=k$ and $f_i=[L:K]s/2$. The place stays unique and unramified in further finite extensions inside the sequence field. In particular, for $k=2,\ s\ge3/4$, if $p$ lies in a tower of Galois steps or steps of degree at most three, then $s=1$. These conclusions concern extensions realized by the rational sequences, a substantive restriction.

## Moving moduli

Theorems 14 and 17 also apply to composite $p$ with $p^2\mid F_n$ and $(\log_{29}p)/n\to s>0$. Suppose $C,M$ are integers of logarithmic height $O(n)$ represented as in Theorem 1, with $M>0$ and $M\mid p-C$. We allow $C=0$. Then
$$
  \log_{29} M\le (s(1-s)+o(1))n,\qquad
  \log_{29}\left|\frac{p-C}{M}\right|\ge(s^2-o(1))n.
$$
At the benchmark threshold, the first exponent is at most $3/16$ and the second is at least $9/16$. The prime factors of $M$ can vary. For example $M=2^a+3^b$ is allowed for nonnegative $a,b=O(n)$ with $2,3\in S$. [Note 00](00-effective-abc.md) gives an unconditional cutoff in the benchmark range without a representation hypothesis.

The Lean and Python files check specific steps involving exponent boxes, local degrees, Taylor determinants, divisibility and scalar bounds. The sequence field, use of the Subspace Theorem and asymptotic statements are written arguments.
