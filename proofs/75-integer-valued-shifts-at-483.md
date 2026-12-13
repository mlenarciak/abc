# Integer-valued polynomial shifts at exponent 483

Let $Q=(169\cdot29^{966}+1)/(50\cdot6{,}358{,}997)$ and $B=1+\lfloor29^{1449/4}\rfloor$. For $Q=p^2c^5$ in positive integers with $p\ge B$, a degree-8191 lattice construction gives **707,201,267,133,661,902,972,021** centered intervals. In each interval one LLL vector suffices to produce a nonzero polynomial vanishing at every candidate solution there. This is a factor of more than 303 fewer intervals than the monomial calculation at the same degree, range, shifts and LLL parameters. The 1,407-digit integer has yet to be decided on this branch. [Baseline and short-vector criterion](74-chebyshev-intervals-at-483.md) · [Executable certificate](../scripts/benchmark_483_integer_shifts.py)

Fixed divisors of integer-valued polynomials on residue sets have a general theory through Bhargava's $P$-orderings. Binomial auxiliary polynomials have also been studied for small modular roots. Here both tails are placed in one finite Laurent-degree window, and the reported improvement is the exact interval count on this particular integer. [Bhargava, *P-orderings and polynomial functions on arbitrary subsets of Dedekind rings*](https://doi.org/10.1515/crll.1997.490.101) · [Chinburg, Hemenway, Heninger and Scherr, §4](https://arxiv.org/abs/1605.08065)

## A polynomial taking integer values on allowed residues

Fix an odd prime $\ell\nmid Q$. Modulo $\ell$, the possible $c$ belong to the square coset $Q(\mathbf F_\ell^\times)^2$, of size $(\ell-1)/2$. The possible $p$ satisfy $Qp^{-2}\in(\mathbf F_\ell^\times)^5$, which describes one fifth-power coset, of size $(\ell-1)/\gcd(5,\ell-1)$. Indeed squaring is bijective on the quotient by fifth powers. At 2, $c\equiv5\pmod8$ since $Q\equiv5\pmod8$. Each prime divisor of $Q$ divides $(13\cdot29^{483})^2+1$ and is $1\pmod4$, so also $p\equiv1\pmod4$.

Let $S=\{a_0,\ldots,a_{s-1}\}$ be one such set of residues, represented by integers. Use the monic degree-$k$ polynomial with roots

$$
 a_{j\bmod s}+\ell\lfloor j/s\rfloor,\qquad 0\le j<k.
$$

If $X\equiv a_i\pmod\ell$, the matching roots number $n_i\ge\lfloor k/s\rfloor$. Their factors in the product contribute $\ell^{n_i}$ times the product of $n_i$ consecutive integers. The latter is divisible by $n_i!$, including for negative inputs, by the integer binomial-coefficient identity. Hence the polynomial at every admissible $X$ is divisible by $\ell^{E_\ell}$, where

$$
 E_\ell=\sum_{j\ge0}\left\lfloor\frac{k}{s\ell^j}\right\rfloor.
$$

In a single class $a\pmod{2^h}$ use roots $a+2^h j$, giving $E_2=hk+v_2(k!)$, with $h=3$ for $c$ and $2$ for $p$. Combine the lower-degree coefficients of the local monic polynomials by the Chinese remainder theorem **modulo the full powers** $\ell^{E_\ell}$. The resulting monic polynomial divided by $M_k=\prod_\ell\ell^{E_\ell}$ takes integer values on all admissible inputs. Only odd primes with $s\le k$ contribute. The certificate checks that every prime it uses is coprime to this $Q$. Lean proves the fixed divisibility on a single arithmetic progression, for every integer evaluation point, and the lower-degree bounds for both Laurent tails. [Lean identities](../lean/BenchmarkSquareHit.lean)

The local exponent is optimal for the stated set of residue classes with unrestricted higher digits. Take the first $k+1$ roots of the same sequence as interpolation nodes. In each residue class there are at most $m+1$ nodes, where $m=\lfloor k/s\rfloor$. For a given node, the product of its differences from the other nodes has valuation at most $m+v_\ell(m!)$: the differences within its class contribute consecutive factorials $j!(n-1-j)!$ and $n-1$ factors of $\ell$ for $n\le m+1$. The sum of the leading coefficients in the Lagrange interpolation formula for any monic degree-$k$ polynomial is 1. Its values at all nodes therefore cannot be divisible by $\ell^{E_\ell+1}$. This limits the denominator available from one residue condition on one variable.

At 5 the fifth power gives more information. Enumerating units modulo 25 gives the four possible classes $p\equiv2,11,14,23\pmod{25}$, distinct modulo 5. Cycle through their representatives with step 25 in each class. The same calculation gives $E_5=2\lfloor k/4\rfloor+v_5(\lfloor k/4\rfloor!)$ for the $p$ coordinate. The extra $\lfloor k/4\rfloor$ powers of 5 give the last row below.

## A larger coefficient lattice

Put $z=pc^2$. The old basis uses $c^a p^b$ with $5b-2a=e$, one canonical pair for each $-L\le e\le D-L$. Let $f_k(c),g_k(p)$ be the degree-$k$ integer-valued polynomials just constructed. Keep the central degrees $-8\le e\le5$ unchanged. For $e>5$ replace $c^ap^b$ by $c^a g_b(p)$. Its other Laurent degrees lie between $-2a\ge-8$ and $e-1$ since $a\le4$. For $e<-8$ replace the row by $p^b f_a(c)$. Its other degrees lie between $e+1$ and $5b\le5$ since $b\le1$. All 159 blocks satisfy $L\ge8$ and $D-L\ge5$.

Order the central basis vectors first, then each tail from the center outward. The change is triangular, with diagonal $1/M_k$ on each replaced row. An individual lower monomial may reduce by a power of $Q$ when expressed in the canonical basis. This preserves its Laurent degree and the diagonal. The determinant is therefore divided by the product $J$ of all the indicated row denominators. Each new generator evaluates to an integer at every true solution before multiplication by the common normalization $(z/z_0)^L$. A common rational denominator can be cleared before LLL and removed when recovering the short polynomial.

In Chebyshev coordinates there is the further determinant divisor $2^{D(D-1)/2}$. The old monomial half-width $h$ may thus be multiplied by any $t\ge1$ satisfying

$$
 t^{D(D+1)/2}\le 2^{D(D-1)/2}J.
$$

Taking $\lfloor th\rfloor$ leaves the strict sup-norm inequality of Note 74 intact on the closed interval. The verifier obtains a downward-rounded logarithm for each prime using $\lfloor256\log_2\ell\rfloor=\operatorname{bitlength}(\ell^{256})-1$, chooses $t$ in steps of $1/64$, and verifies the bound by integer powers. With $\eta=0.51$, $\delta=0.99$ and $3\cdot10^{18}<c\le\lfloor(Q/B^2)^{1/5}\rfloor$, the counts are as follows. [PARI/GP LLL parameters](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Vectors,_matrices,_linear_algebra_and_sets.html#qflll)

| Coefficients and values used | Sufficient intervals |
|---|---:|
| Monomial coefficients, ordinary powers | 214,673,393,391,718,925,523,845,188 |
| Chebyshev coefficients, ordinary powers | 107,362,908,343,404,239,187,505,519 |
| Chebyshev coefficients, ordinary integer-valued binomial shifts on the two tails | 15,418,387,594,774,305,460,583,697 |
| Chebyshev coefficients, shifts integral on the admissible residues | 710,691,568,698,748,538,907,302 |
| Same shifts with the four classes of $p$ modulo 25 | **707,201,267,133,661,902,972,021** |

The last row certifies half-width multipliers from $18208/64$ to $239737/64$ across the blocks. Computing these determinants and counting the intervals does not execute the 8,192-dimensional lattice reductions or enumerate their roots. In particular this improvement leaves open exact equality at 483, the case of arbitrary remaining cofactor after square removal, and uniform benchmark finiteness.

The size of this improvement can also be bounded uniformly in $Q$. For the one-variable denominators used here, $M_k\mid(10k)!$. At an ordinary odd prime $s\ge\ell/10$, so each term $\lfloor k/(s\ell^j)\rfloor$ is at most $\lfloor10k/\ell^{j+1}\rfloor$. At 2 the exponent is at most $3k+v_2(k!)\le4k$, and at the lifted prime 5 it is at most $2k$; both fit inside $(10k)!$. There are at most $D+1$ rows, each with $k\le D$ here. Thus the extra half-width factor from the fixed divisors is at most $((10D)!)^{2/D}\le(10D)^{20}$, and the Chebyshev factor is below 2. At degree polynomial in $\log Q$, these determinant changes can save a power of $\log Q$. They cannot alone save a fixed positive power of $Q$ against the same monomial determinant estimate. This comparison concerns precisely these coefficient and residue changes; the short vectors of other lattices require their own bounds.

A small exact example also exercises root recovery. For $Q_0=1009^2\cdot13^5$, degree 14 and $L=8$, one shifted pivot has denominator 1,056. At half-width 36,000 the new determinant meets the sufficient LLL inequality. The ordinary Chebyshev determinant at this same half-width exceeds its threshold. An actual PARI reduction uses the enlarged lattice, and rational root extraction recovers $(z,p,c)=(170521,1009,13)$ at the closed left endpoint. [Planted LLL and rational root extraction](../scripts/benchmark_483_planted_shifts.gp)
