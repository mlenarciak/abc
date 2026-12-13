# Asymmetric radical bounds and moving square divisors

[Paper 00D](../papers/asymmetric-radical-bounds.pdf) · [General case, 00E](../papers/two-degrees.pdf) · [Height cost, 00F](../papers/compact-height-schedule.pdf) · [Lean endpoints](../upstream/compact/ABCCompact.lean) · [Reproduction](../upstream/compact/README.md)

[OpenAI's proof of abc](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) is the input. We change the orders of vanishing used in the proof, the multiplicities extracted for the integer probes and the numerical schedule. These results use no version of IUT Corollary 3.12. See the [direct transfer](00-effective-abc.md) for positive and signed integer abc and the [first refinements](00a-refining-effective-abc.md) for the earlier estimates.

## The sum of two numbers with small radicals

Write $a+b=c$ with positive coprime $a\le b$. Put $H=\log c$ and $R(n)=\log\operatorname{rad}(n)$. For each integer $m\ge100000$ with $H\ge\exp(\exp(145\cdot10^{30}m^{108}))$, we have
$$
 H-R(c)<32R(ab)+\frac{225H+65\log a}{m}.
$$

The [underlying inequality](../upstream/compact/AsymRate.lean) has smaller constants. With $a=1$ and $6400mR(b)\le H$, we obtain $m(H-R(c))<224.01H$. In particular this holds for $R(b)\le100$.

The change in scale is easiest to see by eliminating $m$. Let $V=(\log\log H)^{1/108}$. If $H>1$, $\log H\ge1$ and $V\ge198600$, then
$$
 \big(H-R(c)-32R(ab)\big)V<447H+130\log a.
$$

With $a=1$ and $R(b)\le100$, this improves to $(H-R(c))V<445H$. The denominator in the relative error is a power of the **third** iterated logarithm of $c$. The earlier estimate uses the fourth iterated logarithm. The price is the fixed coefficient of $R(ab)$. [Formal bounds](../upstream/compact/AsymDefect.lean)

In [00D](../papers/asymmetric-radical-bounds.pdf) we change the three conditions in the count. Two have first weight $(1/2-1/m)D$ at degree $D$, the third $D/4$. Swapping the two inputs cancels the leading average cost. The remaining terms are bounded by a finite geometric tail estimate and a fourth Laplace transform. The [specialization](../upstream/compact/AsymRestore.lean) allows independent affine orders, and the [integer probes](../upstream/compact/AsymForm.lean) use nominal degrees $2T,2T,\lfloor T/16\rfloor$ at a common actual degree parameter $T$.

## The benchmark

Let $T(n)=2^{(2^{2^{50n}})^3}$. If $c=1+b$, $R(b)\le100$, $H\ge T(n)$, and $1900+108k\le50n$ for nonnegative integers $k,n$, then every $h^2\mid c$ satisfies $h^{446\cdot2^k}<c$. This follows from $h\operatorname{rad}(c)\mid c$ and the [parameter comparison](../upstream/compact/AsymKernel.lean).

Take $x=29^j,\ F_j=169x^2+1$. The benchmark consequence is
$$
 6j\ge T(38)\ \Longrightarrow\
 \begin{cases}
 h^{446}<F_j & \text{if } h^2\mid F_j,\\
 F_j^{222}<D^{223}\ \text{and}\ 170^2x<D^2 & \text{if } F_j=DY^2.
 \end{cases}
$$

The quantifiers cover **all square divisors and all cofactors at once**. For a hit with $h^4\ge x^3$ we must have $6j<T(38)$. This holds whether $h$ is prime or composite, even if every prime in the factorization changes with $j$. There is no squarefreeness restriction on $D$. The cutoff remains far too large to decide individual exponents such as 483 and 739 by enumeration. [Benchmark proof](../upstream/compact/AsymBenchmark.lean) · [Exact finite search](../upstream/compact/ShiftSearch.lean)

## Unrestricted triples

For general positive coprime summands, [00E](../papers/two-degrees.pdf) separates the actual degree and the nominal degree used for divisibility. With $L=\log\log\log H$, $H>e,\ L\ge1318$, the result is
$$
 (H-R(abc))(L+19.8)<144H.
$$

[00F](../papers/compact-height-schedule.pdf) gives the height cost. These are the least indices in the **specified feasibility problem** of [ShiftOptimal](../upstream/compact/ShiftOptimal.lean). They do not prove any lower limit on other methods.

| Conclusion for $H\ge T(n)$ | Least feasible $n$ |
|---|---:|
| $R(abc)>7H/8$ | 38 |
| $R(abc)>15H/16$ | 66 |
| $R(abc)>63H/64$ | 266 |
| $R(abc)>127H/128$ | 532 |

For example $4\log r\ge T(266)$ and $r^4+1=DY^2$ imply $D>r^{15/8}$. [Power sums](../upstream/compact/ShiftPowerKernel.lean)

## Quartic weights without a parity restriction

For all coprime $r>v>0$, write $J=\operatorname{rad}(rv(r-v)(r+v))$ and $r^4+v^4=D h^2$ with $D$ squarefree. Put $W=J\sqrt D$. With $H=8\log r$ and $L=\log\log\log H$ as above, [the pointwise bound](../upstream/compact/ShiftDefect.lean) gives
$$
       (4\log r-\log W)(L+19.8)<1152\log r.
$$

For each positive rational $p/q$ there is a [finite exact search](../upstream/compact/ShiftFullSearch.lean) for $W\le r^{4-p/q}$. Equality would give $(J^2D)^q r^{2p}=r^{8q}$, which is impossible at a prime of $r+v$. At $p/q=1/16$ the stopping bound is $r^8<3^{T(532)}$.

The [compiled sieve](../upstream/compact/checks/all_pairs.cpp) tested all **326,387,383** coprime pairs through $r=32768$, finding **2,734** exceptions at $1/16$. Of those, 1,211 have $h>1$. Restricting back to the original odd pairs with $3\nmid rv$ recovers the earlier 830 rows byte for byte. The largest value of $r^{63/16}/W$ in the enlarged box lies strictly between 1854.810 and 1854.811, uniquely at
$$
   (r,v)=(14337,14336),\qquad (J,D,h)=(71051694,31071430177,1649).
$$

Here $r=3^5\cdot59,\ v=2^{11}\cdot7,\ r-v=1,\ h=17\cdot97$. Independent PARI/GP scans covered all 326,387,383 inputs. The [sorted output](../upstream/compact/checks/compare_gp.txt) matched all 2,734 C++ rows byte for byte. The finite computation is separate from the proof of finiteness. [Files, checks and output hash](../upstream/compact/README.md)
