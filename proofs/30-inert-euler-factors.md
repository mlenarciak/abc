# Euler factors for twists supported on inert primes

Fix benchmark data $1+(13\cdot29^b)^2=2dY^2$ and let $\chi_0=\chi_{8d}$ be the primitive quadratic character of $\mathbf Q(\sqrt{2d})$. Thus $d$ is odd, squarefree and prime to $377$. Let $S$ contain the primes of $754d$ and of the chosen twist seeds. Write $I$ for the primes outside $S$ with $\chi_0(p)=-1$. Two choices of positive weight on integers supported on $I$ give different analytic conclusions. For the indicator of squarefree inert-supported integers, Dirichlet GRH gives a natural boundary on $\Re s=0$ for each individual signed series. Allowing prime powers gives an exact quotient of two Dirichlet $L$-functions, while every squarefree kernel still belongs to the same inert family.

## Squarefree Euler factors

Let $\psi$ be a quadratic character, including the trivial character. Enlarge $S$ to contain its ramified primes and any primes to be deleted. In a twisted moment with coefficient index $n$, this includes all $p\mid n$, even when $v_p(n)$ is even. Define, initially for $\Re s>1$,

$$ F_\psi(s)=\prod_{p\in I}(1+\psi(p)p^{-s}),\quad G(s)=\prod_{p\in I}(1-p^{-s}),\quad R_\psi(s)=\frac{L^S(s,\psi)}{L^S(s,\chi_0\psi)}. $$

At a split prime the quotient's local factor is one. At an inert prime it is $(1+x)/(1-x)$, where $x=\psi(p)p^{-s}$. Hence

$$F_\psi(s)^2=R_\psi(s)G(2s),\qquad G(s)^2=G(2s)/R_1(s).$$

Iteration gives the following germ, with branches chosen by the Euler products on the initial half-plane,

$$F_\psi(s)=R_\psi(s)^{1/2}\prod_{j\ge1} R_1(2^js)^{-1/2^{j+1}}. \tag{1}$$

On compact subsets of $\Re s>0$ the tail converges normally after finitely many factors. This follows from absolute convergence of the Euler products at $2^js$ and exponential decay of their logarithms as $j$ grows. Thus continuation along paths avoids a locally finite set. At a nonreal point $\rho$ on $\Re s=1/2$, the local exponent is exactly $\tfrac12\operatorname{ord}_\rho R_\psi$, with zeros counted positively. A branch occurs exactly when the two orders differ by an odd integer. At the real point $1/2$ the simple pole of $R_1$ at 1 gives exponent $\tfrac14+\tfrac12\operatorname{ord}_{1/2}R_\psi$. This is always a branch point.

Here is a short proof of the natural boundary using Dirichlet GRH. At positive height $T$, the counts with multiplicity for the primitive $L(s,\chi_0)$ and $\zeta(s)$ differ by $T\log(8d)/(2\pi)+O_d(\log(2T))$. Hence every interval $[T,T+C_d\log T]$ for sufficiently large $T$ contains an ordinate $\gamma$ at which their multiplicities differ. Each multiplicity is $O_d(\log T)$ by the same zero-counting estimates in a unit interval. Given $t>0$, set $T=2^jt$. At $s_j=(1/2+i\gamma)/2^j$ the only singular factor in (1) is the $j$th one by GRH and nonvanishing on $\Re s=1$ away from 1. Its exponent is a nonzero integer of size $O_d(\log T)$ divided by $2^{j+1}$, hence is nonintegral for large $j$. These points approach $it$. Conjugation gives the negative axis, and closure gives the origin. Every nonzero finite character projection at fixed $n$ has the same boundary. Its summands share the tail in (1), and the remaining finite sum of square roots of $R_\psi$ is holomorphic near each $s_j$ for $j\ge1$. Its integer vanishing order preserves the branch. This proof concerns the fixed-$n$ factors. Continuation of an infinite sum over $n$ requires an independent argument. [Dirichlet zero counts, Theorem 1.1](https://arxiv.org/pdf/2005.02989#page=2) · [Zeta zero counts, Corollary 1.2](https://arxiv.org/pdf/2107.06506#page=2) · [Hashimoto, partial zeta functions for cyclic extensions, §3.1](https://arxiv.org/pdf/math/0608206#page=6) · [Dirichlet GRH input](https://math.mit.edu/~drew/shortgrh/)

The squarefree weight $2^{\omega(u)}$ has signed local factor $1+2x$. Its series is

$$R_\psi(s)R_1(2s)^{-1}H_3(s),\qquad H_{3,p}=\frac{(1+2x)(1-x)}{1+x}\frac{1+x^2}{1-x^2}=1+O(x^3) \quad(p\in I).$$

The other local factors of $H_3$ equal one, so $H_3$ converges absolutely for $\Re s>1/3$. It has no zero on $\Re s=1/2$ since $|2x|=1$ there requires $p=4$. Thus at nonreal points of that line the signed order is precisely $\operatorname{ord}R_\psi$. This is a meromorphic continuation across the critical line. More generally the polynomial $1+(1-\chi_0)\psi X$ has coefficients in the integral character ring, so successive extraction of powers of $L^S(js,\xi)$ continues the product meromorphically to $\Re s>0$. [Kurokawa, Proposition 1](https://doi.org/10.3792/pjaa.60.365)

## A positive weight allowing prime powers

Assign $w(u)=2^{\omega(u)}$ if every $p\mid u$ belongs to $I$, and zero otherwise, with $w(1)=1$. At an allowed prime every positive exponent has coefficient two. Thus

$$\sum_{u\ge1}\frac{w(u)\psi(u)}{u^s}=R_\psi(s),\qquad 1+2\sum_{j\ge1}x^j=\frac{1+x}{1-x}. \tag{2}$$

This continuation is meromorphic on $\mathbf C$. The fixed-character tests on a seed act by a finite projection. For a common odd-negative and even-positive pair, take $H=\langle\chi_{-4},\chi_{13},\chi_{29}\rangle$ and $P(u)=|H|^{-1}\sum_{\eta\in H}\eta(u)$ on integers coprime to $S$. For the even-positive seed alone omit $\chi_{-4}$. The projection tests $\eta(u)=1$ for every generator. Writing $u=kh^2$ with $k$ squarefree gives $P(u)=P(k)$. All selected $k$ therefore retain the one-dimensional ordinary 2-Selmer groups and central nonvanishing of the seed construction. In (2) the filtered series is $|H|^{-1}\sum_{\eta\in H}R_{\eta\psi}$. At $\psi=1$ only the identity term has a pole at 1, since $\chi_0\notin H$ by its 2-adic conductor. The coefficients are nonnegative, so the Wiener–Ikehara theorem gives total selected weight through $X$ asymptotic to $X\operatorname{Res}_{s=1}R_1(s)/|H|$ for fixed data. [Inert kernel and seed tests](28-even-benchmark-twists.md#what-this-gives-for-the-benchmark)

For the functional equation put $n_0>0$ odd squarefree, $n_0^*=(-1)^{(n_0-1)/2}n_0$, and $\psi=\eta\chi_{n_0^*}$. Write $Q(\xi)$ for primitive conductor, $e=1$ when $\eta$ contains $\chi_{-4}$ and zero otherwise, and $g=\gcd(d,n_0)$. Then

$$\frac{Q(\chi_0\psi)}{Q(\psi)}=\frac{8d}{4^e g^2}. \tag{3}$$

At $p\mid d$ twisting introduces conductor $p$ when $p\nmid n_0$ and removes it when $p\mid n_0$. The exponents away from $2d$ agree. At 2 the exponent of $\psi$ is $2e$, while that of $\chi_0\psi$ is three. For example $\eta=\chi_{-4}$ and $n_0=1$ give ratio $2d$. The two primitive real characters have equal parity and root number $+1$. The functional equation for their quotient therefore contributes exactly $(8d/(4^e g^2))^{s-1/2}$ under $s\leftrightarrow1-s$. The explicit factors removed at $S$ must be restored separately for this identity. In particular there is no growing conductor power from the part of $n_0$ coprime to $d$. [Primitive Dirichlet functional equation](https://dlmf.nist.gov/25.15#ii)

## Central values of the genuine twists

Fix one of the seeds $E_*$ and use its original excluded prime set $S$, independent of the moment index. For a selected $u=kh^2$, put $E_k=E_*^{(k)}$ and let $\chi_k$ be the primitive quadratic character of $\mathbf Q(\sqrt k)$, with the trivial character for $k=1$. The Dirichlet twist by the imprimitive symbol $(u/n)$ agrees at odd $n$ with the twist by $\chi_k(n)\mathbf1_{(n,h)=1}$. Both the seed and every selected twist have additive reduction at 2, so the coefficients at even $n$ vanish. At $p\mid k$ the seed has good reduction and the twist has additive reduction. It follows by comparing all Euler factors for $\Re s$ sufficiently large and continuing that the imprimitive central value is exactly

$$L_{\mathrm{imp}}(u,1)=L(E_k,1)\prod_{p\mid h,\ p\nmid k}\left(1-\frac{a_p(E_*)\chi_k(p)}p+\frac1p\right). \tag{4}$$

Every factor lies between $(1-p^{-1/2})^2$ and $(1+p^{-1/2})^2$ by Hasse's bound. The product and its reciprocal are $O_\epsilon(u^\epsilon)$ uniformly in the seed: for sufficiently large $p$ each local bound and its reciprocal is at most $p^\epsilon$, and each small prime occurs only once. Formula (4) also holds when $k$ and $h$ share primes. In that case the shared primes already have trivial Euler factors. As an independent exact check on $X_0(32):y^2=x^3+4x$, at $k=521$ and $h=17$ the genuine and imprimitive modular-symbol values normalized by $\sqrt k/\Omega^+$ are $16$ and $320/17$. Here $a_{17}=2$ and $(521/17)=-1$. [PARI factor and modular-symbol checks](../scripts/inert_euler_factors.gp) · [Comparison of twist Euler factors](https://arxiv.org/pdf/2004.05492#page=15)

For the common pair let $Q=|D_+D_-|$ denote the seed discriminant product. A weighted mean of $|L_{\mathrm{imp},+}(u,1)L_{\mathrm{imp},-}(u,1)|$ on $X/2<u\le X$, with weights $w(u)P(u)$ normalized by their total, would give a genuine common kernel with value product at least that mean times $c_\epsilon X^{-\epsilon}$. The kernel satisfies $k\le X$ and may lie below $X/2$. Its discriminant product is $Qk^2$. On a benchmark exception under the BSD and group-size hypotheses of Note 28 the upper bound is $\sqrt Q\,k\,N^{-3/4}(NkQ)^{o(1)}$. A uniform mean exceeding $\sqrt Q\,X\,N^{-3/4}$ by a fixed power of $N$ for polynomially bounded $X,Q$ would suffice to contradict that upper bound. Obtaining such a lower bound remains open. For a pair of odd coefficient indices $n,m$, multiplicativity gives $(u/n)(u/m)=(u/(nm))$, so (2) still resolves the inner series with all primes dividing $nm$ removed. Estimating the resulting sum over both elliptic coefficient indices remains necessary, and (3) supplies no growing coprime conductor factor for a reflection argument. [Conditional exceptional upper bound](28-even-benchmark-twists.md#what-this-gives-for-the-benchmark)
