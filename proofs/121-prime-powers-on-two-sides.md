# Prime powers covering two sides of an abc triple

Write $a+b=c$ with $a,b$ coprime and positive. Use $H=\log c$, $T=\log H$, $U=\log\operatorname{rad}(abc)$ and $e_p=v_p(abc)$. Choose two of the three sides $X,C$. The [paper](../papers/prime-powers-on-two-sides.pdf) and [TeX source](../papers/prime-powers-on-two-sides.tex) give the following **written results for review**.

* If at most $k$ primes dividing $XC$ satisfy $e_p\ge H/T^3$, for fixed $k\ge1$, then
$$
           T\le U^{2k/(2k+1)+o(1)}.
$$
* For a sufficiently small absolute $c_0>0$, suppose $U\le c_0T^2/\log T$. Let $S$ be any set of $m$ prime divisors of $XC$ with $\sum_{p\mid XC,\ p\notin S}e_p\log p\le H/\sqrt T$. Then
$$
   \prod_{p\in S}\left(1+m\frac{\log p}{T}\right)\ge T^{1/2-o(1)} .
$$

For the first result take $S$ to be the primes meeting the exponent cutoff. The omitted logarithmic mass is at most $HU/T^3$ and the displayed product is at most $(1+U/T)^m$. If $U>c_0T^2/\log T$ the bound on $T$ follows directly. The improving power of $U$ requires a fixed $k$. The other side and the prime factors below the cutoff are unrestricted. [Note 120](120-two-primes-and-signed-rounding.md) treats the general case at a different scale.

**All three sides.** Section 7 applies the two signed parameters from Note 120. With $abc$ in place of $XC$ in the second result, the product is at least $T^{1-o(1)}$. If at most $k$ primes of the entire triple meet the exponent cutoff, this gives $T\le U^{k/(k+1)+o(1)}$.

For the sign choice in Section 7, first negate the difference on $X$. The three differences now sum to zero. Permute the sides and choose an overall sign so the ordered list is $(-L,a',b')$ with $0\le a'\le b'$ and $L=a'+b'>0$. This guarantees $1\le b'\le L$ even if one difference vanishes. At the selected prime on $C$ it gives $(1-Lu_{l_0})_+\le|\theta_{l_0}|$, which Section 6 needs when the prime divides every multiplier.

## Why the lattice indices matter

A simultaneous approximation on the selected primes would give a short parameter $L<T^\rho$, $\rho<1/2$, if the product were too small. The determinant argument in Sections 4–6 of the paper excludes this. It uses three steps.

1. Taking differences in the vertical variable gives a polynomial minor of determinant one that is present on every grid. Its inverse grows slowly enough that the calculation of the determinant needs to charge only the remaining rows.
2. On a descending sequence of grids, the polynomial columns generate a descending sequence of integer lattices. When the rank drops, add enough earlier columns to keep the dimension fixed. The losses due to these additions sum to the total drop. If $I_i$ is the successive index, their product divides a single determinant extending the common minor.
3. At a prime of $C$, a gap of $w_0$ in the column valuations imposes $p^{w_0 k_i}\mid I_i\det B_i$ for the rank deficiency $k_i$ and a binomial minor $B_i$. Summing the logarithms charges the terminal polynomial determinant just once. A larger prime for interpolation on the thin bands supplies the rank needed for $B_i$.

## Verification

* [TwoSideMinor.lean](../lean/TwoSideMinor.lean) proves the exact determinants for the two forms of the common minor.
* [ShellLattice.lean](../lean/ShellLattice.lean) proves the cumulative divisibility for a chain of integral matrix inclusions using [ShellRank.lean](../lean/ShellRank.lean). [TwoSideExponents.lean](../lean/TwoSideExponents.lean) proves the parameter margins.
* The [exact checks](../scripts/two_side_powers.py) cover 25 unit minors, 9,617 inverse entries, 12 sequences of nested grids and 80 additional sequences of integer lattices. The two sets of sequences have 234 rank drops and 319 nontrivial indices. The tests include 120 matrices attaining equality in the rank bound and 36 narrow bands with 20,152 columns.

The proof also uses the local estimates of [Paper 18](../papers/small-radicals-large-exponents.pdf), interpolation from [Paper 22](../papers/interpolation-and-mean-exponents.pdf), and the block comparison of [Paper 23](../papers/two-interpolation-scales.pdf). The construction of the lattices, the estimates on grid sizes and heights and the asymptotic argument are written mathematics. [Note 00](00-effective-abc.md) gives the later result for integer abc and the benchmark.
