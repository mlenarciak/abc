# A uniform sieve for the primes dividing a single benchmark row

Write $F_b=1+169\cdot29^{2b}$, and for $T\ge3$ let $\pi_b(T)$ count the distinct primes $l\le T$ dividing $F_b$. Uniformly for every integer $b\ge0$ and all sufficiently large $T$,
$$
 \pi_b(T)\ll\frac{T}{\log T\,\log\log T}.
 \tag{1}
$$
Write $F_b=DY^2$ with $D$ positive and squarefree. For $b\to\infty$ the largest prime divisor obeys $P^+(D)\gg \log b\,\log_3 b$. More generally, whenever $y\to\infty$ and $y=o(\log b\,\log_3 b)$,
$$
 \prod_{l\mid D,\ l>y} l\ \ge b^{2-o(1)}.
$$
On an exceptional row $p^2\mid F_b$, $p^4\ge29^{3b}$, the unrestricted cofactor $m=F_b/p^2$ contains these primes to odd valuation. All logarithms are natural, with $\log_k$ denoting $k$ iterations when defined.

## The conditions imposed by a single exponent

Take an odd squarefree $d$ prime to $13\cdot29$, and put $r=b\bmod d$ in $[0,d)$. If $l\mid F_b$ is odd then $13\cdot29^b$ has order four modulo $l$, so it is a $d$th power there. Its ratio with $a_r=13\cdot29^r$ is a $d$th power too. Hence $a_r$ must be a $d$th power modulo $l$. This uses the same $b$ for every prime counted in (1).

Let $E=\mathbf Q(\zeta_d,a_r^{1/d})$, $K=\mathbf Q(\zeta_d)$. The prime $13$ is unramified in $K$, and the valuation of $a_r$ above $13$ is exactly one. Eisenstein gives $[E:K]=d$. The splitting field acts faithfully on the roots by affine maps $t\mapsto at+h$ on $\mathbf Z/d$, and its degree $n=d\varphi(d)$ equals the order of the full affine group. By the Chinese remainder theorem the group is the direct product of the affine groups of $\mathbf F_s$ over primes $s\mid d$. For $s$ prime to $2\cdot13\cdot29$, mark a prime $l$ as bad at $s$ if $l\nmid 13\cdot29s$ and $a_{b\bmod s}$ has no $s$th root modulo $l$. A prime divisor of $F_b$ can never be bad. For $l\nmid13\cdot29d$ the two radicands $a_r$ and $a_{b\bmod s}$ differ by an $s$th power. Thus the primes simultaneously bad at every $s\mid d$ are represented in $E$ by the conjugacy class of translations with an invertible translation component modulo $d$. Indeed an affine map of $\mathbf F_s$ is fixed-point-free exactly when it is a nonidentity translation. This is a single conjugacy class of size $\varphi(d)$, giving density $1/d$. Finitely many ramified or excluded primes contribute at most $O(\log(2d))$ to this comparison. With $d=1$ the count is the usual count of primes.

For example, without an effective theorem one obtains $\sup_b\pi_b(T)=o(T/\log T)$. Fix a finite product $d$ of the eligible index primes. Avoiding every bad test has density $\prod_{s\mid d}(1-1/s)$ for each of the finitely many $r$. Take the upper limit in $T$, then let the finite product increase. This single-row statement is compatible with a positive density containing set for the union over all exponents.

## The uniform error term

For $d>1$ squarefree as above with $d\le(\log T)^{1/20}$, let $A_d(T)$ count the simultaneously bad primes. Then uniformly in $b,d$,
$$
 A_d(T)=\operatorname{Li}(T)/d+O_A\bigl(T/(\log T)^A\bigr)
 \quad(A>0\text{ fixed}).
 \tag{2}
$$
Here $E$ is ramified only at primes dividing $13\cdot29d$. Its degree is at most $d^2$, and the Galois discriminant bound gives $\log|\Delta_E|\le n\log n+(n-1)\log(13\cdot29d)\ll d^2\log(2d)$. Therefore $n(\log|\Delta_E|)^2\ll d^6\log^2(2d)=o(\log T)$. The unconditional effective Chebotarev theorem for this one conjugacy class has error at most $O(T\exp(-c\sqrt{\log T}/d))$ plus $d^{-1}\operatorname{Li}(T^\beta)$ if an exceptional real simple zero $\beta$ exists. [Serre, Proposition 6, p. 130](https://www.college-de-france.fr/media/jean-pierre-serre/UPL7902704499476033975_UPL61373_Serre_Chebotarev.pdf#page=9) · [Serre, Theorem 2, p. 132](https://www.college-de-france.fr/media/jean-pierre-serre/UPL7902704499476033975_UPL61373_Serre_Chebotarev.pdf#page=11)

Every such zero comes from a quadratic field of discriminant at most $d$. In fact $E/K$ is cyclic of odd degree, so all its nontrivial Hecke characters pair off under conjugation. Their $L$-functions are entire and paired vanishing orders at real arguments are equal. Abelian zeta factorization therefore forces any simple real zero of $\zeta_E$ to occur in $\zeta_K$. Apply the same pairing to the Dirichlet factorization of $\zeta_K$. Since the Riemann zeta function has no real zero in $(0,1)$, a primitive real quadratic character of conductor $f\mid d$ has this zero. Apply Stark's bound in degree two to that quadratic field. This gives $1-\beta\gg(\sqrt f+\log(2f))^{-1}$ for its exceptional zero. If $\beta$ is outside that field's exceptional region, the larger bound $1-\beta\gg1/\log(2f)$ already suffices. Thus both terms in the Chebotarev remainder are $O_A(T/(\log T)^A)$ throughout the stated range. The prime number theorem with its classical error term handles $d=1$. [Thorner–Zaman, equation (1-4)](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-s.pdf#page=2)

## Sieve bound and the squarefree kernel

Apply Selberg's upper sieve to the finite set of rational primes through $T$, with the bad tests indexed by $s\le Z=(\log T)^{1/40}$, $s\nmid2\cdot13\cdot29$. A prime can equivalently be labeled by the product of its bad indices, with multiplicities in the resulting sequence allowed. The local density is $g(d)=1/d$ and (2) applies through $Z^2$. The main term is at most $\operatorname{Li}(T)/G(Z)$, where
$$
 G(Z)=\sum_{d\le Z,\,(d,754)=1}\frac{\mu^2(d)}{\varphi(d)}\gg\log Z.
$$
The last inequality follows by replacing $\varphi(d)$ with $d$ and partial summation using the positive density of squarefree integers coprime to $754$. The error is at most $\sum_{d\le Z^2}3^{\omega(d)}O_A(T/(\log T)^A)$, negligible for $A=4$ since $3^{\omega(d)}\le d^2$. Every prime counted by $\pi_b(T)$ survives. This proves (1). [Elkies, Selberg's upper bound sieve](https://people.math.harvard.edu/~elkies/M229.22/sieve.pdf#page=2)

Write $F_b=DY^2$ with $D$ squarefree. The fundamental-unit and class-number estimate gives $D\gg(b/\log b)^2$ for large $b$. [Note 12, regulator bound](12-supported-pell-units.md)

With $P=P^+(D)$, (1) gives $\log D\le\sum_{l\mid F_b,l\le P}\log l\ll P/\log_2 P$. Hence
$$
 P^+(D)\gg \log b\,\log_3 b.
$$
More precisely, if $y=y(b)\to\infty$ with $y=o(\log b\,\log_3 b)$, then the part of $D$ made of primes greater than $y$ is at least $b^{2-o(1)}$. This follows by the same weighted estimate at $y$, splitting at $y=(\log b)^{1/2}$ if necessary. On every exceptional row $m=F_b/p^2$ has the form $D(Y/p)^2$ and therefore contains all these kernel primes to odd valuation. Moreover $m<p$ for large exceptional $p$ since $m\le170p^{2/3}$, so these primes differ from $p$.

Finally partial summation in (1) gives $\sum_{l\le y,l\mid D}1/l\ll 1+\log_3 y$. For $y=\log D$ the tail is at most $\log D/(y\log y)$. The Euler product and convergence of $\sum_l1/l^2$ then give, with an absolute constant $C$,
$$
 \frac{\varphi(D)}D\gg(\log_3 D)^{-C}.
$$
Consequently the factor $(\log_2 N)^\gamma$ in the denominator of the modular-degree lower bound can be replaced by $(\log_3 N)^C$ on exceptional indices, since $N=96512(D/2)^2$. [Note 13, modular-degree endpoint](13-prime-support.md) · [Note 16, density for the union of rows](16-benchmark-prime-orders.md)

The estimate (1) only controls the distribution of its prime divisors. A single prime factor of size comparable to $D$ remains compatible with $D\ll x^{1/2}$, so finiteness of exceptional primes still requires additional input.

## Finite arithmetic controls

The standard-library replay enumerates affine maps to verify the counts of maps with a fixed point and maps failing in every local factor. It compares modular exponentiation tests with literal root searches, checks the prime divisors through 800 of three progression rows, and verifies a local obstruction and a surviving prime that does not divide the chosen row. [Arithmetic replay](../scripts/benchmark_support_sieve.py)
