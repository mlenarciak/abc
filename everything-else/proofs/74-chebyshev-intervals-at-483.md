# Chebyshev intervals for the exact fifth-power cofactor at 483

Let $Q=(169\cdot29^{966}+1)/(50\cdot6{,}358{,}997)$ and $B=1+\lfloor29^{1449/4}\rfloor$. Every solution in positive integers of $Q=p^2c^5$ with $p\ge B$ lies in a collection of **107,362,908,343,404,239,187,505,519 centered intervals** for the integer $z=pc^2$. The computation certifies the interval widths and counts. Enumerating roots across these intervals remains open. [Cofactor and squarefree-kernel bound](70-the-exact-squarefree-kernel-at-483.md)

Write $R=\lfloor (Q/B^2)^{1/5}\rfloor$. Since $Q=c(pc^2)^2$, the kernel bound gives $3\cdot10^{18}<c\le R$. Consequently $\lceil\sqrt{Q/R}\rceil\le z\le\lfloor\sqrt{Q/(3\cdot10^{18}+1)}\rfloor$. On a centered interval put $z=z_0+hw$, $-1\le w\le1$, with $z_0-h>0$. For $-L\le e\le D-L$, take the unique nonnegative pair $(a,b)$ satisfying $5b-2a=e$ and either $a<5$ or $b<2$. The identities $c=Q/z^2$ and $p=z^5/Q^2$ give the polynomial

$$
F_e(w)=(z/z_0)^L c^a p^b
       =Q^{a-2b}z_0^e(1+hw/z_0)^{e+L}.
$$

At a solution, every integer combination of the $F_e$ is $(z/z_0)^L$ times an integer. In monomial coefficients, their matrix is triangular by degree. With $n=D+1$ and $A=\sum_e(a-2b)$, its determinant in absolute value is $\Delta=h^{Dn/2} Q^A z_0^{-Ln}$.

Write the same polynomial as $\sum_{k=0}^D t_k T_k(w)$ in the Chebyshev polynomials of the first kind. The leading coefficient of $T_k$ is $2^{k-1}$ for $k\ge1$, and $T_0=1$. The inverse triangular change of coefficients therefore gives determinant $2^{-D(D-1)/2}\Delta$. Moreover $T_k(\cos t)=\cos(kt)$, so the supremum of the polynomial on the interval is at most $\sqrt n\,\|(t_k)\|_2$.

For an LLL-reduced coefficient lattice of determinant $\Delta_*$, the first vector has length at most $\alpha^{D/4}\Delta_*^{1/n}$, where $\alpha=1/(\delta-\eta^2)$. Clearing a common rational denominator and scaling back preserves this bound. A supremum bound strictly below $((z_0-h)/z_0)^L$ forces the resulting nonzero polynomial to vanish at every solution in the interval. Its roots are sufficient to recover all such $z$.

On a block with lower endpoint $s$, the monomial half-width $h$ is certified by

$$
 n^2\alpha^D h^{2D} Q^{4A/n}<s^{4L}.
$$

This inequality follows by canceling $z_0^{-L}$ from the two sides of the short-vector test. Every interval in the block starts at or above $s$. In Chebyshev coefficients the determinant saving allows the half-width $H=\lfloor th\rfloor$ for any rational $t\ge1$ with $t^n\le2^{D-1}$. Indeed $H^{Dn/2}\,2^{-D(D-1)/2}\le h^{Dn/2}$. The new center can be placed $H$ integers after the start, covering $2H+1$ consecutive integers. This construction also covers the last, possibly shorter, part of each block.

At $D=8191$ the verifier uses $\eta=51/100$, $\delta=99/100$ and $\alpha=10000/7299$, the documented parameters of PARI/GP `qflll`. All rows use the same 159 contiguous blocks and shifts. [PARI/GP reference](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Vectors,_matrices,_linear_algebra_and_sets.html#qflll)

| Half-width multiplier $t$ | Sufficient intervals |
|---:|---:|
| $1$ | 214,673,393,391,718,925,523,845,188 |
| $15/8$ | 114,492,476,475,583,426,946,050,805 |
| $4095/2048$ | **107,362,908,343,404,239,187,505,519** |

The script uses floating point to propose a shift and a half-width. It certifies each half-width with exact integer upper bounds for $Q^{4A/n}$ and lower bounds for the right side, checks $t^n\le 2^{D-1}$ by integer powers, and verifies both endpoints of the cover. On the earlier range $c>2\cdot10^{15}$ with $(\eta,\delta)=(0.50,0.99)$, the same $15/8$ construction gives 113,714,906,476,206,306,149,306,215 intervals, below the proposed $1.3107\cdot10^{26}$ lower barrier there. These are sufficient covering counts for the specified coefficient norm. No lower bound for all algorithms follows. Run `python3 scripts/benchmark_483_chebyshev.py` to replay the current range. [Integer certificate](../scripts/benchmark_483_chebyshev.py)
