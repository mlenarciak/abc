# The squarefree kernel of the cofactor at 483

At the second benchmark index let
\[
 U=13\cdot29^{483},\qquad C=50\cdot6{,}358{,}997,\qquad
 Q=(U^2+1)/C=d a^2
\]
with $d$ squarefree and $a>0$. The integer $Q$ has 1,407 decimal digits, is coprime to $C$, and is $5\bmod 8$. The squarefree kernel satisfies $d>3\cdot10^{18}$. The field $\mathbf Q(\sqrt{-d})$ has at least **443,044,741** ideal classes, and the class of a prime above 11 has order divisible by a prime greater than 1,021. [Original cofactor](64-the-second-period-nine-trace.md#what-is-known-about-the-unrestricted-integer-at-483)

## A lower bound from quadratic characters

For each odd prime $l\le349$ the integer $Q$ is a unit modulo $l$. Thus $d$ is in $Q(\mathbf F_l^\times)^2$ modulo $l$, and $d\equiv5\pmod8$. These are necessary tests on every integer proposed as the kernel. A complete search through $3\cdot10^{18}$ gives zero integers passing all of them.

For the meet-in-the-middle step put
\[
 A=8\cdot3\cdot11\cdot17\cdot19\cdot29\cdot31\cdot47\cdot53,
 \qquad B=5\cdot7\cdot13\cdot23\cdot37\cdot41\cdot43.
\]
Enumerate $0\le x<A$ for which $Bx$ passes the tests at $A$, and $0\le y<B$ for which $Ay$ passes the tests at $B$. The tables have 45,208,800 and 2,993,760 entries. By the Chinese remainder theorem every allowed residue has a unique such pair. The integer $Bx+Ay$ lies between zero and $2AB$, so the search checks both $Bx+Ay$ and $Bx+Ay-AB$ in the target range. On the default interval through $10^{17}$ the first stage has 103,826,177,184 pairs. The filters through 89, 107 and 349 leave 362,309,208, 21,770,971 and zero respectively. Four further disjoint intervals complete the wider search. All upper endpoints are included.

| From just above | Through | CRT pairs | Through 89 | Through 107 | Through 349 |
|---:|---:|---:|---:|---:|---:|
| $10^{17}$ | $5\cdot10^{17}$ | 415,304,643,751 | 1,449,240,810 | 87,073,304 | 0 |
| $5\cdot10^{17}$ | $10^{18}$ | 519,130,816,691 | 1,811,555,652 | 108,863,851 | 0 |
| $10^{18}$ | $2\cdot10^{18}$ | 1,038,261,636,785 | 3,623,087,759 | 217,674,887 | 0 |
| $2\cdot10^{18}$ | $3\cdot10^{18}$ | 1,038,261,731,969 | 3,623,010,604 | 217,675,531 | 0 |

Run `python3 scripts/benchmark_kernel_483.py --extended` for all five intervals. In particular the proof of exclusion does not assume that a probable prime is prime, or that a cofactor has been factored. [Replay and planted controls](../scripts/benchmark_kernel_483.py)

For any $p^2\mid Q$ one has $p\mid a$ when $p$ is prime. Hence $Q/p^2=d(a/p)^2\ge d$. In the more restrictive case $Q=p^2c^5$ one also has $d=\operatorname{sf}(c)\le c$, because $Q=c(pc^2)^2$. Insert the lower bound for $d$ in each inequality separately. Under the benchmark condition the common lower endpoint is $1+\lfloor29^{1449/4}\rfloor$, which has 530 digits. Writing $L=3\cdot10^{18}$, the respective upper endpoints $\lfloor\sqrt{Q/(L+1)}\rfloor$ and $\lfloor\sqrt{Q/(L+1)^5}\rfloor$ have **694** and **658** digits. The 681-digit examples from Note 68 still meet the unrestricted size test, and the sharpened bound for an *exact* fifth-power cofactor excludes them. [Nearby integers in the four allowed residue classes](68-odd-valuation-primes-on-the-unrestricted-rows.md#the-residual-cofactor-at-exponent-483)

## Distinct ideal classes from small split primes

Since $d\equiv5\pmod8$, the maximal order of the imaginary quadratic field is $\mathbf Z[\sqrt{-d}]$. Put $X=\lfloor\sqrt{3\cdot10^{18}}\rfloor=1{,}732{,}050{,}807$. Among the odd primes $l\le10^6$, exactly 39,169 satisfy $(-Q/l)=1$. They split in the field since $Q=da^2$ and $l\nmid Q$. Form integral ideals of norm at most $X$ using just these split primes. For each rational prime use at most one of the two prime ideals above it, to any positive exponent.

All the resulting ideals represent **different classes**. If $I,J$ have the same class, $I\bar J=(z)$ for an integral $z$. Its norm satisfies $N(z)=N(I)N(J)\le X^2<d$. Writing $z=u+v\sqrt{-d}$ gives $v=0$. Thus $I\bar J$ has equal exponents at the two primes above each $l$. The difference of the two exponents in $I$ must equal the corresponding difference in $J$, which determines both exponents because at most one is positive. Hence $I=J$.

For an eligible integer norm $n$ there are exactly $2^{\omega(n)}$ choices of ideal. The verifier sums these weights by choosing the least prime factor and its exponent. A least prime above the square root of the remaining limit must occur alone. The total including norm one is **443,044,741**. Already the default bound $d>10^{17}$ gives 92,809,133 distinct classes by the same count. [Integer count and direct small control](../scripts/benchmark_kernel_483.py)

## The class of a prime above 11

Since $d\equiv5\pmod8$, the maximal order of $\mathbf Q(\sqrt{-d})$ has discriminant $-4d$. The prime 11 splits and does not divide $Q$. Either ideal above 11 gives the same order in the class group because the two classes are inverses. Put
\[
 H=4Q,\qquad E=\prod_{l\le1021\ {\rm prime}}l^{\lfloor\log_l H\rfloor}.
\]
This exponent has 803,254 bits. Every positive integer at most $H$ with all prime factors at most 1,021 divides $E$. The class number $h(-4d)$ is at most $4d$. Indeed a reduced form $(A,B,C')$ has $|B|\le A\le C'$ and $3A^2\le4d$. For $T=\lfloor\sqrt{4d/3}\rfloor\ge1$ there are at most $\sum_{A=1}^{T}(2A+1)=T^2+2T\le3T^2\le4d$ such forms.

Here is an exact test of principality without knowing $a$ or $d$. Start in the class group of discriminant $D=-4Q$, raise a prime form of norm 11 to $E$, and take a primitive representative $(A,B,C')$ with $3\nmid A$. Set $r=3^{1474}>\sqrt Q$. Lift the representative to $(A,rB,r^2C')$ of discriminant $Dr^2$ and raise it to
\[
 \phi_D(r)=3^{1473}\bigl(3-(D/3)\bigr).
\]
The natural map from the order of discriminant $D$ to the maximal order takes our prime form to one of the classes above 11. If the projected class to the power $E$ were principal, the final class would map to the principal class of discriminant $-4dr^2$. This uses $\gcd(3,Q)=1$. Its reduced representative would then have square leading coefficient. In fact the identity has leading coefficient 1. In the nonidentity case Proposition A.2 applies with conductor $a$ even when $a$ is composite, since $dr^2>a^2$ and any intermediate conductor only strengthens the inequality. These are deterministic implications of the class group maps. [Mulder, Lemma 3.6 and Proposition A.2](https://arxiv.org/pdf/2308.06130)

The computed reduced leading coefficient is **6 modulo 37**. Quadratic reciprocity gives $(6/37)=-1$. Thus the projected class to the power $E$ is nonprincipal, proving the claimed prime divisor of its order. A positive control uses $Q'=269\cdot1009^2$, the split prime 5 and $h(-4\cdot269)=22$. There the same lift with exponent 22 recovers leading coefficient $1009^2$. [PARI/GP computation](../scripts/benchmark_kernel_class_group.gp)

The prime divisor of this class order and a hypothetical prime $p$ with $p^2\mid Q$ play different roles. Neither computation excludes the full 483 size window or gives a uniform result as the benchmark exponent varies.
