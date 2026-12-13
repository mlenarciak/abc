# An oriented squareclass restriction at trace 739

Let \(U=13\cdot29^{739}\), \(N=U^2+1\). On either nonaxial signed integral word take \(A>0\), \(R\ne0\) even, \(A\) even, and \(F=1+AR\). Write

\[
 |F|=13^e29^j W,\qquad (W,377)=1,\qquad w=\operatorname{sf}(W).
\]

Here \(w\) is the positive product of the primes of odd valuation in \(W\). For \(29\mid F\), Note 69 gives \(j=1\). On this branch the following are the least squareclasses passing the signed congruence, the two genus characters of Note 73, splitting at each prime of \(w\), and the root orientation below.

| Sign of \(F\) | Parity of \(e\) | Earlier minimum | Minimum with root orientation |
|---|---:|---:|---:|
| Positive | Even | 389 | **509** |
| Positive | Odd | 17 | **433** |
| Negative | Even | 11 | **11**, with \(A\equiv3\pmod{11}\) |
| Negative | Odd | 7 | **7**, with \(A\equiv2\pmod7\) |

These are lower bounds on actual rows. Whether any endpoint occurs at the exact trace remains open. The proof allows composite \(P\) and arbitrary square factors in \(W\).

[Signed trace and earlier residue tests](73-splitting-at-exterior-trace-primes.md)

## The product of root characters

For every odd prime \(q\mid F\), the actual first digit is a root of

\[
 A^2-2UA-1\equiv0\pmod q.
\]

Indeed modulo \(F\) the four-digit half-word \((A,AF^3,AF,AF^2)\) has matrix \(\left(\begin{smallmatrix}1&A\\0&1\end{smallmatrix}\right)\). Its Gram entries satisfy \(P\equiv1+A^2\) and \(D\equiv A\). The trace \(2U=(AF^4+R)P+2D\) is therefore \(A+R\bmod F\), and \(AR\equiv-1\bmod F\).

The signed words at this trace have \(A+R\equiv2\pmod4\), hence \(F\equiv1\pmod8\). This parity follows by reducing the trace of the four digit matrices modulo 4 on the even pairs. Put \(V=|F|\) and write \(A=2^h a\) with \(a>0\) odd. Then \((2/V)=1\). When \(F>0\), quadratic reciprocity gives \((a/V)=(V/a)=1\), since \(V\equiv1\pmod a\). When \(F<0\), \(V\equiv7\pmod8\) and \(V\equiv-1\pmod a\). Reciprocity gives \((a/V)=(-1/a)(V/a)=1\). Consequently

\[
  \left(\frac{A}{|F|}\right)=1,
  \qquad \boxed{\prod_{q\mid w}\left(\frac{A}{q}\right)=1}.
\]

For the second identity, any contributing \(q=13,29\) has \(A\equiv\pm1\pmod q\). Both values are squares since \(q\equiv1\pmod4\). All even valuations disappear from the Jacobi symbol. This proof includes primes dividing \(P\). If \(q\mid N\) the root is repeated, and the same residue symbol is defined because its root is a unit.

For \(q\nmid N\) the two roots are \(u\) and \(-u^{-1}\), so their symbols agree for \(q\equiv1\pmod4\) and are opposite for \(q\equiv3\pmod4\). In the first case, either choice of \(i^2=-1\pmod q\) gives the fixed test

\[
 \left(\frac{u}{q}\right)=\left(\frac{2(U+i)}{q}\right),
 \qquad (u+i)^2=2u(U+i)\pmod q.
\]

Thus a product of an odd number of negative fixed signs is impossible when every prime of \(w\) is \(1\bmod4\). Switching roots at any chosen set of primes \(3\bmod4\) multiplies the product by \((-1)^{\#\text{switched primes}}\). The two root symbols can individually be negative on genuine signed words. For example \((A,R)=(2,16)\) gives \(F=33\) and \((2/3)=(2/11)=-1\), while \((2,-80)\) gives \(F=-159\) and \((2/3)=(2/53)=-1\). Both traces are \(2\bmod16\).

## The finite check

For \(j=1\), write \(a=e\bmod2\) and \(\sigma=\operatorname{sign}(F)\). The three elementary tests are

\[
 \sigma13^a29w\equiv1\pmod8,\qquad (w/5)=(-1)^a,\qquad (w/61)=-1.
\]

For the two symbols, \(5,61\) divide \(N\) to exponent one and hence divide \(m=N/P^2\). The word norm \((1+At)^2-mA^2=F\), with \(m=t^2+F^4\), makes \(F\) a nonzero square at both primes. In fact \(q\mid F\) gives \(2t\equiv R\not\equiv0\pmod q\), so \((F,m)=1\). The symbols of \(13,29\) at 5 are \(-1,+1\), and at 61 they are \(+1,-1\). The first congruence follows from \(F\equiv1\pmod8\) because odd squares are \(1\bmod8\).

For each squarefree \(w\) up to the displayed endpoint, factor it by trial division and list the roots of \(u^2-2Uu-1\) modulo every prime divisor. Up to 509 the only odd prime divisors of \(N\) are 5 and 61, already excluded, so the root test is equivalent here to quadratic splitting. Retain a candidate if one root per prime gives character product \(+1\). Before this last test, the complete positive candidate lists through the respective new endpoints are \(389,509\) for even \(e\) and \(17,193,433\) for odd \(e\). In particular the enumeration includes all composite \(w\) in the ranges. The negative lists through their endpoints are respectively \(11\) and \(7\).

| \(q\) | \(U\bmod q\) | Roots with their quadratic signs |
|---:|---:|---|
| 7 | 6 | \(2:+,\;3:-\) |
| 11 | 5 | \(3:+,\;7:-\) |
| 17 | 7 | \(3:-,\;11:-\) |
| 193 | 42 | \(117:-,\;160:-\) |
| 389 | 281 | \(57:-,\;116:-\) |
| 433 | 387 | \(98:+,\;243:+\) |
| 509 | 250 | \(83:+,\;417:+\) |

At 509 both roots have \((1+u^2\mid509)=-1\). This is the fixed simplest-quartic sign of Note 73, whereas the two root signs \((u\mid509)\) are positive. An integral word there would require \((P/509)=-1\), consistent with \(P\equiv1+A^2\pmod{509}\).

The standalone [standard-library replay](../scripts/benchmark_739_root_characters.py) computes every residue and finite list directly, and checks both signed reciprocity laws from the digit matrices on 256 genuine words.

## Both positive endpoint orientations persist at the named primes

Let \(U=13\cdot29^{739}\). Choose \(w=509\) and \(d=29\cdot509\), or \(w=433\) and \(d=13\cdot29\cdot433\). Let \(a_w\) be either of the two trace roots at \(w\), namely \(83,417\) for 509 and \(98,243\) for 433. For every \(k\ge2\) there are infinitely many **positive integer digit words** with

\[
 F=dS^2,\quad (F,P)=1,\quad A\equiv a_w\pmod w,
 \quad T(A,R)\equiv 2U\pmod{(2\cdot5\cdot13\cdot29\cdot61\cdot w)^k}.
\]

They have \(v_{29}(F)=1\), and \(v_{13}(F)=2\) for 509 or 1 for 433. Their Pell denominators satisfy \(P^4\ge(T(A,R)/2)^3\). In particular all four choices survive the conductor and trace tests at these primes to arbitrary simultaneous finite precision. The trace equality and primality of the Pell denominator are global conditions beyond this assertion.

### Local points

At an odd test prime \(q\) fix \(S=1\), except take \(S=13\) when \(q=13\) and \(w=509\). Set \(f=dS^2\) and consider the digit trace at \((a,(f-1)/a)\) as a rational function \(H_f(a)\) on local units. The following entries give a root of \(H_f(a)=2U\bmod q\) followed by its derivative modulo \(q\).

| \(w\) | 5 | 13 | 29 | 61 | \(w\) |
|---:|---|---|---|---|---|
| 509 | \(4,1\) | \(1,2\) | \(1,2\) | \(49,24\) | \(83,321\) or \(417,273\) |
| 433 | \(4,1\) | \(1,2\) | \(1,2\) | \(11,20\) | \(98,162\) or \(243,79\) |

The listed values follow by multiplying the four digit matrices modulo \(q^2\). Since \(a\) is a unit the derivative is \((H_f(a+q)-H_f(a))/q\bmod q\). All entries lift by Hensel's lemma. At 2 take \(A=4\). Reducing the digit trace polynomial \(T(4,R)\) coefficientwise modulo 2 gives \(R\). Hence it has an even 2-adic root for the desired trace. Since \(d\equiv1\pmod8\), \((1+4R)/d\) is a 2-adic square and supplies the needed odd \(S\).

### Realizing the squareclass on integer words

Write \(A=4C\). We will construct \(C=x^2-dy^2>0\) with \((x,y)=1\). At 2 choose \(x=1,y=0\) locally. At \(13,29,w\) the prescribed \(C=A/4\) is a unit square, so take \(x=\sqrt C,y=0\) locally. At 5 and 61, \(d\) is a unit square. Choose \(c^2=d\) locally, and put

\[
 x=(1+C)/2,\qquad y=(1-C)/(2c).
\]

These are local norm representations of the lifted \(C\), and \(x,y\) never both vanish modulo a test prime. Choose \(y\ne0\) by the Chinese remainder theorem at all named primes, then choose \(x\) in the required local classes. At every other prime dividing \(y\) prescribe \(x\equiv1\). Take \(x\) large enough for \(C>0\). Local precisions may be raised before gluing, in particular by two powers at 2 to allow division by 4 in \(R\). Now \(C\) is odd and coprime to every named prime. All the primes of \(d\) are named, so \((C,d)=1\). Also \((x,C)=1\), as a prime dividing both would divide \(dy^2\) and hence \(y\).

Prescribe \(S\equiv y/x\pmod C\). Then \(dS^2\equiv1\pmod C\). This is compatible with every local restriction on \(S\). Because \(d\equiv1\pmod8\) and \(S\) is odd, \(F-1=dS^2-1\) is divisible by \(4C\), and \(R=(dS^2-1)/(4C)\) is even. To ensure \((F,P)=1\), use \(P\equiv1+A^2\bmod F\). The primes of \(d\) miss \(1+A^2\), as the displayed roots show. At every additional prime of \(1+A^2\) prescribe \(S\equiv1\). This condition is consistent at the named primes, including 13, where \(A\equiv1\). It is also consistent modulo \(C\) because \((C,1+A^2)=1\). Arbitrarily large positive lifts for \(S\) give infinitely many positive integer words with the stated properties.

For the size inequality the positive four digits give \(P\ge A^8 F^{12}\) and \(0<D<P\), since the top row dominates the lower row. The center is \(2t=AF^4+R\), with \(R+2\le AF^4\). Consequently \((t+1)^3\le A^3F^{12}\le P\), and \(T(A,R)/2=tP+D<(t+1)P\).

### What the conductor sees

For the word's own half-trace \(u\) one has \(u^2+1=mP^2\). At \(5,61\) its valuation is one once the congruence holds modulo the prime squares. Therefore both primes have inertia order four in the cofactor cyclic quartic, and both \(t,F\) are units. At \(13,29,w\) one has \(q\mid F\), \(q\nmid Pm\). Both values of the cofactor quartic radicand are local squares. The fixed quartic sign is \((P/q)=(1+A^2\mid q)\), negative at \(13,29\), and positive at 433 or negative at 509 for either root. At these primes \(t\) is a unit, so the trace lock for a prime of the real Gaussian coefficient has no application here. All fields in the assertion are totally real. Ramification at a moving prime dividing \(P\), and behavior at other primes of \(t\), are additional data.

The [independent replay](../scripts/benchmark_739_surviving_orientations.py) checks the finite-difference derivatives, lifts at each odd prime to the ninth power, and the dyadic square through \(2^{14}\). Four pinned actual words verify \((F,P)=1\), the exact trace congruence modulo \(256(5\cdot13\cdot29\cdot61\cdot w)^2\), both local radicands and the size inequality. The denominators of these controls have 3,665 to 3,723 bits.

## The product of fourth-power signs at the ramified odd primes

Let \(U=13\cdot29^{739}\), \(N=U^2+1=mP^2\), \(F=1+AR\), \(2t=AF^4+R\), \(m=t^2+F^4\), and \(Q=1+At\) on either signed integral word. Put \(D=\operatorname{sf}(N/2)\). Every \(\ell\mid D\) is \(1\bmod4\), divides \(m\), and misses \(F\). The norm identity \(Q^2-mA^2=F\) makes \(F\) a nonzero square at \(\ell\). Write \((F/\ell)_4=F^{(\ell-1)/4}\bmod\ell\in\{1,-1\}\). Then

\[
 \prod_{\ell\mid D}(F/\ell)_4=(-1)^{(F-1)/8}.
\]

In particular, suppose \(F\equiv9\pmod{16}\) and \(F\) is a fourth power at both 5 and 61. Some prime \(\ell>10^6\) with odd valuation in \(N/610\) has \(F\) square and nonfourth modulo \(\ell\). The bound follows by trial division on the fixed integer \(N\). Extended division through \(10^{10}\) strengthens this same witness to \(\ell>10^{10}\). [Extended division at 739](82-orders-on-both-sides-of-a-cofactor-prime.md)

For the proof, \((Q,F)=1\) follows from \(2Q=1+F+A^2F^4\), and \((Q,m)=1\) follows from the norm identity and \((F,m)=1\). At \(\ell\mid D\), both square roots of \(F\) have the same quadratic symbol, since \(\ell\equiv1\pmod4\). Thus \((F/\ell)_4=(Q/\ell)\) and the displayed product is \((Q/(m/2))\). The odd center \(t\) and \(F\equiv1\pmod8\) give \(m/2\equiv1\pmod4\). Quadratic reciprocity and the norm identity give

\[
 (Q/(m/2))=(2/Q)(m/Q)=(-2/Q)(F/Q).
\]

Here \(Q>0\) on both signed words, and \((A,Q)=1\). For signed \(F\equiv1\pmod8\), reciprocity gives \((F/Q)=(Q/|F|)=(2/|F|)=1\), using \(2Q\equiv1\pmod F\). Finally the digit trace modulo 16 on even pairs is \(A+R\bmod16\). Hence \(A+R\equiv2\pmod{16}\), \(t\equiv1\pmod8\) and \(Q\equiv1+A\pmod8\). The cases \(A\equiv0,2,4,6\pmod8\) give signs \(+,+,-,-\), corresponding respectively to \(F\equiv1,1,9,9\pmod{16}\).

The fourth-power hypothesis at 5 and 61 can be imposed on the surviving \(w=433,509\) local constructions. In the [norm and CRT proof](#both-positive-endpoint-orientations-persist-at-the-named-primes), take the local unit square root \(S=d^{-1/2}\) instead at those two primes. This fixes \(F=1\) there. The respective roots \(A=2U\bmod q\) are \(4,39\), with trace derivatives \(1,20\). The norm construction goes through and \(A=4\) at 2 gives \(F\equiv9\pmod{16}\). Thus the forced ramified prime supplies information on the remaining kernel while these two squareclasses persist at the named places.

There is a complementary formula for the product of the fixed simplest-quartic signs at primes of \(F\). Put \(V=|F|\) and \(h=|A-R|/2\), a positive odd integer on these trace residues. Then

\[
 (P/V)=\bigl((1+A^2)/h\bigr).
\]

Indeed \(P\equiv1+A^2\equiv2A(A-R)/2\bmod F\). The [exterior orientation](#the-product-of-root-characters) gives \((2A/V)=1\). If \(A<R\) then \(F>0\) and \((-1/V)=1\). Thus \((P/V)=(h/V)=(F/h)=((1+A^2)/h)\). This includes zero Jacobi values when \((P,F)>1\). When \((P,F)=1\), Note 73 identifies the left side with the product of the fixed Gaussian signs at all primes of \(F\), counted with multiplicity. The comparison between these two sets of primes is a reciprocity identity. It leaves the exterior kernel unknown.

The [standard-library replay](../scripts/benchmark_739_surviving_orientations.py) verifies the signed identity on 256 words, both localized trace lifts at \(F=1\), and all prime divisors of \(N\) up to one million.
