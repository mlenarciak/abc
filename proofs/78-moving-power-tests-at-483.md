# A seventh-power obstruction on the actual 483 models

Set $F_b=1+(13\cdot29^b)^2$ and $Q=F_{483}/(50\cdot6{,}358{,}997)$. Both 69-digit residual primes used for the eight rational and four combined Gaussian prime models in Note 70 fail the same moving-prime test. More precisely, if either of those primes divides some $F_b$, then $b\equiv1\pmod7$. This excludes $b=483$, including for the models that satisfy the rational norm equation modulo every integer through 349 and both Gaussian quartic-symbol conditions.

Write $u=13\cdot29^{483}$. The explicit identity

$$
 (-13\cdot29^{482})^{483}-13=-13(u^{482}+1)
$$

shows that 13 is a 483rd power modulo $F_{483}$, since $482=2\cdot241$ and $u^2\equiv-1\pmod{F_{483}}$. Thus every prime $q\mid Q$ satisfies $13^{(q-1)/\gcd(483,q-1)}\equiv1\pmod q$. This criterion concerns the proposed moving divisor $q$. It applies to every prime of an arbitrary cofactor and to the size-qualified square prime itself.

For both residuals $r$ the gcd is 7. Let $\chi_r(x)=x^{(r-1)/7}\bmod r$. The positive residues of $\chi_r(13)$ are

| Residual prime $r$ | $\chi_r(13)$ |
|---:|---:|
| 193885960850977029560926254788604296226826213385183096351172295626917 | 163895962386002418912598743823847209088661027705753742715408351778369 |
| 669926630438408832145117700490377875131527831982677327473052823562853 | 11552386645086654211758194678365424501159667499202168727556045917447 |

In each case $\chi_r(29)=\chi_r(13)^{-1}\ne1$. Since all fourth roots of unity are seventh powers, any hit $r\mid F_b$ gives $1=\chi_r(13)\chi_r(29)^b$. The seventh root of unity $\chi_r(29)$ has order seven, proving the claimed index restriction. The earlier implication that a seventh-power 29 forces a seventh-power 13 cannot reject either prime by itself. As a positive control the known actual-row prime $q=6{,}358{,}997$ divides $F_{483}$ exactly once, has $\gcd(q-1,483)=7$, and satisfies $13^{(q-1)/7}\equiv1\pmod q$. The primary Gaussian prime $-281+2506i$ above it divides $U+i$ and sends $i$ to 3869701 modulo $q$. It also satisfies the oriented moving quartic equality from Note 70. This prime was removed in the definition of $Q$.

The finite-field argument is related to the arbitrary-index Kummer hits of Notes 55 and 68. Here the factorization $483=3\cdot7\cdot23$ makes 13 itself a power, and the explicit symbols for the two model residuals determine the incompatible class of $b$. Note 52's irreducibility and order lattice concern a different conclusion. The numerical near equalities in Note 70 continue to hold for their stated moduli. Existence of an actual $Q=p^2c^5$ remains open.

## Exact survival fraction for the old residual character conditions

Consider all primes $r\equiv5\pmod{16}$ having $(r/\ell)=(Q/\ell)$ at each odd prime $\ell\le349$, before imposing a finite size window. Since $Q\equiv2\pmod3$, $Q\equiv2\pmod7$ and $(Q/23)=-1$, these primes satisfy $r\equiv2\pmod3$, $r\bmod7\in\{1,2,4\}$ and $r\not\equiv1\pmod{23}$. Hence the 483rd-power condition is automatic in the two classes $2,4\pmod7$. The three classes occur with equal relative prime density by CRT and Dirichlet's theorem.

In any one of the eligible arithmetic progressions with $r\equiv1\pmod7$, exactly a seventh of its primes make 13 a seventh power. Indeed let $K=\mathbf Q(\zeta_M)$ for its full modulus $M$ divisible by 7. The field $\mathbf Q(13^{1/7})$ has degree seven by Eisenstein and is real and nonnormal. It cannot be a subfield of the abelian extension $K$. Since $K$ contains $\mu_7$, $K(13^{1/7})/K$ is therefore cyclic of degree seven. Over any fixed Frobenius of $K$ acting trivially on $\mu_7$, the seven lifts act on the roots of $X^7-13$ as the seven translations, exactly one with a fixed root. Chebotarev gives the fraction $1/7$ in that progression. The resulting exact relative survival density is **$2/3+(1/3)(1/7)=5/7$**. It is a density for these congruence and power tests, before imposing incidence in the fixed integer. [Milne, Algebraic Number Theory, Theorem 8.31](https://www.math.ucsd.edu/~csorense/teaching/math204B_W19/Milne_ANT.pdf#page=148)

The verifier regenerates the two prime certificates, checks the exact symbols and reads all twelve affected model records. The commutative-ring proof of the explicit root is formalized for every exponent $4k+3$. [Previous controls](70-the-exact-squarefree-kernel-at-483.md#prime-models-on-both-sides-of-the-actual-cofactor) · [Moving-power replay](../scripts/benchmark_483_seventh_power.py) · [Lean identity](../lean/BenchmarkSquareHit.lean)

## A quartic character for the actual squarefree kernel and every cofactor

Write $Q=da^2$ with $d$ squarefree. There is a quartic Dirichlet character $\Psi$ modulo $6032=16\cdot13\cdot29$ such that

$$
 \Psi(d)=\Psi(Q)=1,\qquad \Psi(Q/t^2)=1\quad(t^2\mid Q).
$$

The same equality holds for $c$ in $Q=p^2c^5$, including composite $c$. Here is an explicit choice of $\Psi$. For a unit $n$ write $(-1)^{(n-1)/2}n\equiv5^{j_2}\pmod {16}$, $n\equiv2^{j_{13}}\pmod {13}$ and $n\equiv2^{j_{29}}\pmod {29}$. Set $\Psi(n)=i^{j_2+j_{13}+j_{29}}$. The element 5 has order four on the units $1\pmod4$ modulo 16. The element 2 has orders 12 and 28 at 13 and 29. Thus the definition is independent of exponent representatives. The square of the 16-component is $(2/n)$, as one checks on the eight odd residues. The squares of the other components are the two Legendre symbols. Quadratic reciprocity gives $\Psi(n)^2=(754/n)$ for positive odd $n$ prime to 754. The verifier includes explicit residue tables and checks their multiplicativity, then checks the square against an independent Jacobi-symbol algorithm on every one of the 2,688 units modulo 6032.

Every prime $q\mid Q$ satisfies $(754/q)=1$. Indeed $q\equiv1\pmod4$ and $U=13\cdot29^{483}$ has order four modulo $q$, so $(U/q)=(-1)^{(q-1)/4}=(2/q)$. Also $U=377(29^{241})^2$. Multiplying gives $(754/q)=1$. Thus every positive divisor $a'$ of $Q$ satisfies $\Psi(a')^2=1$. Removing any square divisor leaves $\Psi$ unchanged, and $Q\equiv3813\pmod {6032}$ has $\Psi(Q)=1$. For the fifth-power cofactor use $\Psi(c)^5=\Psi(c)$. This uses the restrictions on the prime divisors of the actual $Q$, beyond the local fact that $Q/d$ or $Q/c$ is a square.

There are 168 units $c\bmod6032$ satisfying the earlier conditions $c\equiv5\pmod8$, $(c/13)=(Q/13)$ and $(c/29)=(Q/29)$. Exactly 84 have $\Psi(c)=1$. Restricting to $c\equiv5\pmod {16}$ gives 42 survivors from 84. On these fixed-16 classes, multiplying the 13-component by $-1$ and leaving every other component fixed preserves each old Legendre symbol and flips the quartic sign, since $-1=2^6\bmod13$. The Chinese remainder theorem realizes this involution on every old progression with a fixed class modulo 7. Thus imposing both the quartic and the preceding moving-prime filter retains exactly **$5/14$** of the primes satisfying the old kernel characters through 349 and $r\equiv5\pmod {16}$, as a relative prime density before the finite size cutoff.

For an independent counterexample to the old character sieve, the certified prime

```
542027999949980504959169125200886308970399187887604339979286828939877
```

lies inside the actual residual-prime window, is 5 modulo 16, passes all kernel characters through 349 and has $\gcd(483,r-1)=1$. Its residue modulo 6032 is 2421 and $\Psi(r)=-1$. Both original Note 70 residuals instead have $\Psi=1$ and fail the moving seventh-power test. [Quartic-character verifier](../scripts/benchmark_483_quartic_kernel.py)

## Replacement controls with nontrivial cubic and seventh symbols

Each of the four possible classes $P\equiv2,11,14,23\pmod {25}$ admits two certified 533-digit prime norms. One gives $P^2r^5<Q$ and the other gives $P^2r^5>Q$. The two residual primes are

```
r₁ = 155808171171786931145109540282896450945779713325205691397171749197957
r₂ = 174662413653082062566040671972259024710214813467543625134408778266213
```

With $B=\lfloor29^{1449/4}\rfloor+1$ and $C=3\cdot10^{18}+1$, the eight pairs satisfy $C\le r$, $B^2r^5\le Q$, $B\le P\le\lfloor\sqrt{Q/C^5}\rfloor$, $r\equiv5\pmod {16}$ and $P\equiv9\pmod {16}$. For every pair the exact integer discrepancy satisfies

$$
10^{-115}\ \le\ \frac{|P^2r^5-Q|}{Q}\ <\ 10^{-114}.
$$

Both residuals have $\gcd(483,r-1)=1$, so every unit modulo $r$ is a 483rd power. At $P$ the cubic condition is nontrivial in all eight cases. The seventh-power condition is also nontrivial in classes 11 and 14. In each row $13^{(P-1)/\gcd(483,P-1)}\equiv1\pmod P$.

| $P\bmod25$ | Residual prime | $\gcd(483,P-1)$ | First odd prime $\ell$ for which $u$ fails to be an $\ell$th power modulo $r$ | Same test modulo $P$ |
|---|---|---:|---:|---|
| 2, 23 | $r_1$ | 3 | 79 | 59 |
| 11, 14 | $r_2$ | 21 | 13 | All odd primes through 349 pass |

Write $G=(u+i)/(17261+4473i)$ and choose the primary Gaussian primes $\alpha,\beta$ of norms $P,r$ recorded in the verifier. Each pair simultaneously satisfies

$$
P^2r^5\equiv Q\pmod {\operatorname{lcm}(1,\ldots,349)},\qquad
\alpha^2\beta^5\equiv G\pmod {42{,}978{,}000}.
$$

Each residual passes every square-kernel character through 349 and satisfies $\Psi(r)=\Psi(Q)=1$. Both Gaussian primes pass the oriented quartic law from Note 70. At both rational primes $n=P,r$, the unit $-(13\cdot29^{227})^{-2}$ is a 512th power modulo $n$. [Earlier Gaussian conditions](70-the-exact-squarefree-kernel-at-483.md#prime-models-on-both-sides-of-the-actual-cofactor)

The next tests in the table distinguish both residuals from an actual divisor of $Q$. If $r\mid F_b$, then $13\cdot29^b$ has order four modulo $r$ and is an $\ell$th power for every odd prime $\ell$. At the displayed first failure, let $\chi(x)=x^{(r-1)/\ell}\bmod r$. The verifier checks that $\chi(13)$ and $\chi(29)$ are nontrivial and enumerates the solutions of $\chi(13)\chi(29)^b=1$. At $r_1$ this forces $b\equiv57\pmod {79}$, while $483\equiv9\pmod {79}$. At $r_2$ it forces $b\equiv12\pmod {13}$, while $483\equiv2\pmod {13}$. The exact fifth-power factorization question for $Q$ remains open.

Run `python3 scripts/benchmark_483_joint_power_models.py` from the repository root with PARI/GP installed. The verifier reconstructs each Gaussian prime from integer coordinates, checks the signs and bounds, and regenerates and validates ECPP certificates for all eight $P$ and both $r$. [Joint verifier](../scripts/benchmark_483_joint_power_models.py)
