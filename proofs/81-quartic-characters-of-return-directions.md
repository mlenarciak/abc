# The actual cofactor in the fourteenth-power return lattice

Let \(U=13\cdot29^b\), \(b=227+256j\), \(K=(U^2+1)/2=sp^2\), \(p>7\) prime and \(p\nmid s\). Put \(R=(U+1)/(U-1)\). Write \(\lambda_1,\lambda_2\) for the Euclidean successive minima of the exponent lattice of \((U^rR^t)^4=1\bmod p^{14}\). On the three actual rows, any size-qualified \(p\) satisfies

| \(b\) | lower bound for \(2s\lambda_1/p^6\) | lower bound for \(2s\lambda_2/p^6\) |
|---:|---:|---:|
| 227 | \(\sqrt{17}\) | \(\sqrt{617}\) |
| 483 | \(\sqrt8\) | \(\sqrt{353}\) |
| 739 | \(\sqrt{97}\) | \(\sqrt{292}\) |

The bound \(2s\lambda_1/p^6\ge\sqrt8\) holds on every benchmark row. The additional prime character tests below can raise the first column on each of the three rows. The existence of a size-qualified prime on these rows remains open.

## Exact coefficient lattice

Let \(\pi\) be the primary Gaussian prime over \(p\) dividing \(U-i\). Write \(\eta=U+(K-1)i=\pi^4\eta_s\) and \(\pi^8=A+2Bi\), where \(N\eta_s=s^2\). Put \(I=U(1+K)\bmod s^2\). Then \(I\equiv U\bmod s\) and \(I^2+1=3K^2+2K^3\bmod s^2\). For \(s=1\), all congruences modulo \(s^2\) are vacuous.

At precision \(p^{14}\), [Note 71](71-exponent-lattices-at-a-square-hit.md#the-local-return-modulo-the-fourteenth-power) gives \(w=r+it=\pi^4v\), \(x+iy=\overline{\eta_s}v\), and the residual congruence \(x+2\iota_p y=0\bmod p^8\), with \(\iota_p^2=-1\) and \(\iota_p\equiv U\bmod p^2\). All three steps are reversible by the logarithmic slope calculation in that note. Thus \(x+2iy\) lies in \((\pi^8)\). As \(A\) is odd, parity of the imaginary coordinate gives unique integers \(M,N\) such that

\[
 x+2iy=\pi^8(M+2Ni),\qquad x=AM-4BN,\quad y=BM+AN.
\]

The remaining condition \(\overline{\eta_s}\mid x+iy\) is exactly \(x-Iy=0\bmod s^2\). Indeed \(\eta=-((U-i)/(1+i))^2\), and the two conjugate factors of \(U^2+1\) are coprime at every odd prime. Thus for \(q^a\Vert s\) the factor of \(\overline{\eta_s}\) is the conjugate of the oriented prime over \(q\), to exponent \(2a\). Its evaluation sends \(i\) to \(-I\bmod q^{2a}\). Combine these conditions by the Chinese remainder theorem. The coefficient lattice is consequently

\[
 (A-IB)M-(4B+IA)N=0\pmod{s^2}.
\]

It has index \(s^2\), since the coefficient change has determinant \(A^2+4B^2=p^8\), a unit modulo \(s^2\). For \(H=M^2+4N^2\),

\[
 p^8H=x^2+4y^2=s^2|v|^2+3y^2,\qquad |w|^2\ge\frac{p^{12}}{4s^2}H.
\]

The exact least positive multiplier on any primitive direction \((M_0,N_0)\) is \(s^2/d\), where \(d=\gcd(s^2,x_0-Iy_0)\) and \((x_0,y_0)=(AM_0-4BN_0,BM_0+AN_0)\). Since \(d\mid x_0^2+y_0^2\), computing it only requires \(I\) modulo \(\gcd(s^2,x_0^2+y_0^2)\).

## Necessary conditions independent of the moving prime

For \(q^a\Vert s\), put \(i_q=I\bmod q^{2a}\) and \(\pi_\pm=\pi(\pm i_q)\). The relation \(x=i_qy\) gives

\[
 \pi_+^8(M+2i_qN)+3\pi_-^8(M-2i_qN)=0\pmod{q^{2a}}.
\]

Write \(t=\min(v_q(M),v_q(N))\). When \(t<2a\), divide both coordinates by \(q^t\) and call the result \((m,n)\). Both \(m+2i_qn\) and \(m-2i_qn\) are then units modulo \(q\), since the two linear forms cannot both vanish on a nonzero pair and \(q\nmid6\). The residue

\[
 D(m,n)=-\frac{m+2i_qn}{3(m-2i_qn)}
\]

must be an eighth power. When \(t\ge2a\), this prime supplies no test on the primitive direction. In particular at the compulsory \(q=5\) both \(\pi_\pm^8\) equal one, so \(M\equiv UN\equiv2N\bmod5\). The first nonzero score allowed by this line is \(H=8\), solely at \(\pm(2,1)\).

There is also a whole-row test. Let \(K_0\) be \(K\) with every prime dividing \(3H\) removed to full multiplicity. For every \(q\mid s\) with \(q\nmid3H\), the norm identity gives \(3p^8H\equiv(3y)^2\bmod q\). The factor \(p^2\) contributes trivially to the Jacobi symbol. Hence \((3H/K_0)=+1\). For example \((39/K)=-1\) uniformly, because \(K\equiv1\bmod24\) and \(K\equiv2^{-1}\bmod13\). This excludes \(H=13\).

Apply the two tests to the following prime powers of the *actual* \(K\). The displayed primes all have precisely the indicated valuations and fall below any qualifying \(p\). Enumerate \(0\le N\le\lfloor\sqrt H/2\rfloor\), \(|M|\le\lfloor\sqrt{H-4N^2}\rfloor\), taking \(M>0\) at \(N=0\). The first point and the first linearly independent point surviving the necessary conditions are as follows.

| \(b\) | Prime powers tested | First \((H,M,N)\) | First transverse \((H,M,N)\) |
|---:|---|---|---|
| 227 | \(5,613,794215501\) | \((17,-1,2)\) | \((617,-19,8)\) |
| 483 | \(5^2,6358997\) | \((8,2,1)\) | \((353,-17,4)\) |
| 739 | \(5,61\) | \((97,9,2)\) | \((292,16,3)\) |

These finite enumerations and the injective real-linear coefficient change prove both successive-minimum bounds in the first table.

## Quartic reciprocity distinguishes candidate directions

Write \(\mathcal B=(U-i)/(1-i)=(U+1)/2+i(U-1)/2\). It is primary, with norm \(K\equiv1\bmod16\). Its prime factors use the orientation \(i\mapsto U\bmod q\), and \(\pi^2\Vert\mathcal B\). For a primitive direction \((m,n)\) with \(Z=m+2in\), \(\gcd(3N(Z),K)=1\), put \(D=-Z/(3\overline Z)\). If the direction itself is realized, all oriented prime factors of \(\mathcal B/\pi^2\) have quartic symbol \([D/\mathfrak q]_4=1\) by the eighth-power test. Therefore

\[
 \left[\frac D{\mathcal B}\right]_4
 =\left[\frac D\pi\right]_4^2
 =\left(\frac{3N(Z)}p\right).
\]

The last equality follows from \(D=-Z^2/(3N(Z))\) and \(p\equiv1\bmod4\). If this identity fails, at least one \(q^a\Vert s\) has \([D/\mathfrak q]_4\ne1\) and every feasible scalar multiple \(k(m,n)\) satisfies \(q^{2a}\mid k\).

For \((m,n)=(2,1)\) one has \(D=-i/3\). The unit supplement gives \([-i/\mathcal B]_4=1\) because \(K\equiv1\bmod16\). Also \([3/\mathcal B]_4=[-3/\mathcal B]_4=[\mathcal B/(-3)]_4=-1\). Here \(-3\) is primary with norm 9, so the reciprocity sign is one. The final symbol is \(\mathcal B^2\bmod3=-1\), since \(U\equiv-1\bmod3\). Thus a primitive realization of \((2,1)\) requires \((6/p)=-1\), equivalently \(p\equiv13,17\bmod24\). Together with the exclusion at 13, this raises the uniform first score from 8 to at least 17 for \(p\equiv1,5\bmod24\).

At 483 the same \(D\) is an eighth power at both 5 and 6,358,997. If \((6/p)=+1\), there must be a different \(q\mid s\) where the fourth-power condition fails. By the trial division of the actual residual cofactor in Note 70, \(q>10^{10}\). Every feasible \(k(2,1)\ne(0,0)\) then has \(|k|>10^{20}\). The first possible score at 483 rises to 353 on this branch.

For the remaining primitive candidates in the next table, \(h=N(Z)\) is prime and coprime to \(K\). Gaussian quartic reciprocity gives

\[
 \left[\frac{D}{\mathcal B}\right]_4
 =-\left[\frac{\mathcal B}Z\right]_4\left[\frac{\mathcal B}{\overline Z}\right]_4^{-1}.
\]

Use the primary associate of each denominator. The signs from changing \(Z\) by \(-1\) vanish because \([-1/\mathcal B]_4=1\), and the reciprocity signs vanish since \(K\equiv1\bmod16\). The exponents in the middle column give the two symbols as powers of \(i\), obtained in \(\mathbf F_h\) by exponentiating \(\mathcal B\) to \((h-1)/4\) in the two orientations. [Cox, Theorem 4.21](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=94)

| \(b\) | \((m,n),h\) | Exponents at \(Z,\overline Z\) | Necessary condition |
|---:|---|---|---|
| 227 | \((-1,2),17\) | \(2,0\) | \((51/p)=+1\) |
| 483 | \((-17,4),353\) | \(2,0\) | \((1059/p)=+1\) |
| 739 | \((9,2),97\) | \(0,2\) | \((291/p)=+1\) |

If \((51/p)=-1\) at 227, every screened direction below 617 is \(k(-1,2)\) with \(|k|\le6\), too small to absorb \(q^{2a}\ge25\). Thus the first score is at least 617. At 739, \((291/p)=-1\) raises the first score to 292. At 483, \((6/p)=+1\) and \((1059/p)=-1\) raise the first score to 797. After removing the multiples of \((2,1)\), the first two surviving scores in the finite tests at 483 are 353 at \((-17,4)\) and 797 at \((11,13)\).

## Controls on original and modified bases

On the original row \(b=45283\), \(p=61\) has valuation two, is regular at 29, and satisfies \((6/p)=-1\). On \(b=182499\), \(p=101\) has valuation two, is regular and satisfies \((6/p)=+1\). The exterior prime \(941\Vert s\) witnesses failure of the quartic condition in the latter case. The exact least positive scalar on \((2,1)\) is \(s^2/5\) on both rows. Both primes fall below the size cutoff. The denominator varies on genuine original rows. At \(b=26598883,p=197\) the exact multiplier is \(s^2/745\), and at \(b=42256099,p=149\) it is \(s^2/9985\). These give positive cofactor cancellations at 149 and 1997 respectively, beyond the compulsory 5. The replay verifies the resulting returns by modular exponentiation and reconstructs the coefficient pairs of both shortest independent lattice vectors obtained by direct discrete logarithms at \(p\).

For \((U,p,s)=(117,37,5)\), the two descriptions give the same reduced squared minimum \(3719977253831368253\) and the least multiplier on \((2,1)\) is 5. On the size-qualified modified base \(U=13\cdot9273413118746149\), \(p=20976502479253\), \(s=5\cdot137\cdot24109\), the two descriptions again give the same successive minima and the least positive multiplier is \(54546832012445\). Positive and negative fourth-power tests also use the actual fixed factors at 227, 483 and 739. The bounds above constrain a return on a given square-hit row. They do not force a return below the exclusion length.

[Direct arithmetic replay](../scripts/benchmark_cofactor_directions.py) · [Normalized image and the higher levels](80-normalized-gaussian-return-lattices.md)
