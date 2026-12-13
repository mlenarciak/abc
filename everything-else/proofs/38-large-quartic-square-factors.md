# Large square factors of a sum of two fourth powers

Let $a>b>0$ be coprime odd integers, $3\nmid ab$, and write
$$
a^4+b^4=2d h_1^2,\qquad d\ \text{odd and squarefree}.
$$
For $X\le a\le2X$ let $N(X,Y)$ count the pairs with $h_1\ge Y$. There are constants $A>0$ and $X_0$ such that, uniformly for $X\ge X_0$ and $Y\ge1$,
$$
 N(X,Y)\ll \frac{X^2}{Y}
   + X^{4/3}(\log X)^{-1/4+A/\log\log\log X}. \tag{1}
$$
In particular $N(X,Y)=o(X^{4/3})$ when $Y/X^{2/3}\to\infty$. At $Y\asymp X^{2/3}$ the first term of (1) is still of order $X^{4/3}$. The bound uses ordinary Mordell–Weil rank moments. The separate tests for which kernels can occur, and the conditional saving in the power of $X$, appear in [Note 35](35-quartic-kernel-sieve.md).

## Counting small square factors by ideals

Put $\mathcal P=\{p:p\equiv1\bmod8\}$. Every prime dividing $d h_1$ belongs to $\mathcal P$, since $a/b$ has order eight modulo every odd prime divisor of $a^4+b^4$. For an integer $h$ supported on $\mathcal P$, the congruence $(b/a)^4\equiv-1\bmod h^2$ has exactly $4^{\omega(h)}$ root classes, by simple-root lifting and the Chinese remainder theorem. Distinct reduced fractions $b/a$ in one class have a nonzero determinant divisible by $h^2$. They lie in $(0,1)$ at mutual distance at least $h^2/(4X^2)$. There are therefore at most $4^{\omega(h)}(1+4X^2/h^2)$ pairs of square factor $h$. [Primitive-slope spacing in Note 25](25-prescribed-linear-powers.md)

In the fixed quartic field $K=\mathbf Q(\zeta_8)$, every $p\in\mathcal P$ splits into four prime ideals of norm $p$. For each $p^e\Vert h$ choose one of those four ideals and raise it to exponent $e$. Their products give $4^{\omega(h)}$ distinct integral ideals of norm $h$. The number of integral ideals of $K$ of norm at most $H$ is $O_K(H)$. Consequently, for $B,Y\ge1$,
$$
 \sum_{\substack{h\le H\\p\mid h\Rightarrow p\in\mathcal P}}
 4^{\omega(h)}\ll H,\qquad
 \#\{(a,b):X\le a\le2X,\ Y\le h_1\le B\}
 \ll B+X^2/Y . \tag{2}
$$
For the tail weighted by $h^{-2}$, summing the first bound over $2^jY\le h<2^{j+1}Y$ gives $O(1/Y)$. [Counting ideals of bounded norm](https://math.mit.edu/classes/18.785/2017fa/LectureNotes19.pdf#page=7)

## Averaging the multiplicity of a kernel

Write $\mathcal D(M)$ for the squarefree $d\le M$ supported on $\mathcal P$. The mean-value upper bound of Shiu at modulus one, applied to this multiplicative indicator, and Mertens' theorem in the progression $1\bmod8$ give
$$
 \#\mathcal D(M)\ll \frac{M}{\log M}
    \exp\left(\sum_{\substack{p\le M\\p\in\mathcal P}}\frac1p\right)
 \ll \frac{M}{(\log M)^{3/4}} . \tag{3}
$$
Here $M\ge3$. [Shiu's estimate, Theorem A](https://www.pollack-math.net/brunmultiplicative4.pdf) · [Williams, Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Let $S_X(d)$ count all pairs of kernel $2d$ in the height interval. The associated rational point on $E_{2d}:y^2=x^3+4d^2x$ recovers the primitive positive slope from its abscissa. Its canonical height is at most $L=\log(2X)+O(1)$, and the minimum positive canonical height $\lambda_d$ is at least $\frac18\log(2d)-O(1)$. Height is the squared norm on the free Mordell–Weil lattice. Packing balls of radius $\sqrt{\lambda_d}/2$ about the points, and allowing for the uniformly bounded torsion, yields
$$
 S_X(d)\ll (1+2\sqrt{L/\lambda_d})^{r(d)}.
$$
Here $r(d)$ is also the rank of $C_d:y^2=x^3-d^2x$ since the quotient of $C_d$ by $(0,0)$ is $E_{2d}$. In particular, for $d\ge X^{1/2}$ the base is at most $9+o(1)<16$. More generally for each fixed $\kappa>0$ the base is bounded by a constant $K_\kappa>1$ when $d\ge X^\kappa$. For small $d$ we use the uniform per-kernel bound $S_X(d)\ll_\eta X^\eta$ for every $\eta>0$. [Height estimates and the uniform per-kernel bound in Note 20](20-counting-moving-primes.md)

For $d>1$ in $\mathcal D(M)$ the quadratic field $\mathbf Q(\sqrt d)$ has discriminant $d$. The eigenspace decomposition under its involution gives
$$
 \operatorname{rank} C_1(\mathbf Q(\sqrt d))
 =\operatorname{rank} C_1(\mathbf Q)+\operatorname{rank} C_d(\mathbf Q)
 =r(d),
$$
since $C_1$ has rank zero. Smith's Theorem 1.1 for $C_1/\mathbf Q$ and quadratic extensions gives constants $c,C>0$ such that
$$
 \sum_{\substack{d\in\mathcal D(M)\\d>1}} e^{m r(d)}
 \ll M e^{Cm^2}\qquad (0<m<c\log\log\log M)
$$
for large $M$. Indeed these fields are a subset of the quadratic extensions of absolute discriminant at most $M$, of which there are $O(M)$. [Smith, *The distribution of Selmer groups in twist families II*, Theorem 1.1](https://arxiv.org/pdf/2207.05143#page=2)

For any fixed $K>1$, choose $q=c\log\log\log M/(2\log K)>1$ and $m=q\log K$. Hölder's inequality and (3) give
$$
 \begin{aligned}
 \sum_{\substack{d\in\mathcal D(M)\\d>1}}K^{r(d)}
 &\ll \left(\frac{M}{(\log M)^{3/4}}\right)^{1-1/q}
             (M e^{Cm^2})^{1/q} \\
 &\ll_K M(\log M)^{-3/4+O_K(1/\log\log\log M)}. \tag{4}
 \end{aligned}
$$
After taking the $q$th root the moment costs $\exp(O_K(q))$. This fits the indicated loss since $(\log\log\log M)^2\le\log\log M$ for large $M$.

Take $B=X^{4/3}(\log X)^{-1/4}$. For $h_1>B$ we have $d\le M=16X^4/B^2$. Summing over $d<X^{1/2}$ costs $O(X^{3/4})$ by Note 20 with $\eta=1/4$. For the remaining $d$ use (4) with $K=16$. Since $M=16X^{4/3}(\log X)^{1/2}$, the resulting bound is $X^{4/3}(\log X)^{-1/4+O(1/\log\log\log X)}$. Adding (2) proves (1).

## Critical Hausdorff gauges for 11-adic targets

Fix $C>0$ and $0<\delta<2$. As in Note 25, let $E_{\delta,C}$ consist of the $\xi\in\mathbf Z_{11}$ admitting infinitely many admissible pairs with $11\nmid b$, $|a/b-\xi|_{11}\le Ca^{-2}$ and $h_1\ge a^\delta$. For the gauge $g_{s,t}(r)=r^s(\log(1/r))^{-t}$ at small radii, the following Hausdorff measures vanish. [Definition and dimension bound in Note 25](25-prescribed-linear-powers.md)

| Range | Critical $s$ | $\mathcal H^{g_{s,t}}(E_{\delta,C})=0$ whenever |
|---|---:|---:|
| $0<\delta\le2/3$ | $1-\delta/2$ | $t>1$ |
| $2/3<\delta<4/3$ | $2/3$ | $t>3/4$ |
| $4/3\le\delta<2$ | $2-\delta$ | $t>1/4$ |

In the dyadic shell $X=2^j$, each pair gives a ball of diameter at most $CX^{-2}$. For the first two rows take $Y=X^\delta$ in (1). In the first row the shell costs $O(j^{-t})$ in the gauge. In the second the contribution of the first term in (1) is exponentially small, and the second costs $j^{-t-1/4+o(1)}$.

For the last row put $\beta=4-2\delta>0$. Count directly by $d\le16X^\beta$. Kernels below $X^{\beta/2}$ cost $O_\delta(X^{3\beta/4})$ using Note 20 with $\eta=\beta/4$. For larger kernels use the packing bound with $K_{\beta/2}$ and (4), giving $O_\delta(X^\beta(\log X)^{-3/4+o(1)})$ pairs in all. At $s=\beta/2$ this costs $j^{-t-3/4+o(1)}$. In each stated range the series over shells converges, so its tails cover the limsup set at arbitrarily small total gauge cost.

There is also a Haar-measure consequence for slower growing square factors. For any thresholds $Y_j\ge1$ with $\sum_j1/Y_j<\infty$, the Haar measure of targets admitting hits with $h_1\ge Y_j$ in infinitely many shells is zero. Each ball has measure $O_C(2^{-2j})$, so (1) gives a summable bound. Taking $Y_j=j^{1+\varepsilon}$, and then a countable intersection in $\varepsilon$ and $C$, shows that for Haar-almost every target all sufficiently large approximants at any fixed $C$ satisfy $h_1\ll_\varepsilon(\log a)^{1+\varepsilon}$ for every $\varepsilon>0$.
