# A positive period-thirteen word at the first two traces

Put $f=av-1$, with $a\ge2$ and $v\ge1$ integers. No benchmark row at $b=227$ or $483$ has the six-digit half-word

$$
       (a-1,\ 1,\ af^3-1,\ af-1,\ 1,\ af^2-1).
$$

The claim permits an arbitrary integer part of the continued fraction and arbitrary prime factors of the cofactor. For positive even $a,v$ these words occur as genuine minimal periods of length thirteen, with the size bound required by the benchmark. One example below also has a prime denominator and a squarefree cofactor. The exclusions at the two indices use the signed trace polynomial from Note 64. [Signed trace certificate](64-the-second-period-nine-trace.md) · [Lean matrix and size transfer](../lean/PellThirteenWords.lean)

## Converting the signed digits

Write $C(x)=\left(\begin{smallmatrix}x&1\\1&0\end{smallmatrix}\right)$. Ordinary multiplication gives

$$
C(a-1)C(1)C(b-1)C(c-1)C(1)C(d-1)=C(a)C(-b)C(-c)C(d).
$$

Take $(b,c,d)=(af^3,af,af^2)$ and let $H$ be the resulting matrix. This is exactly the signed four-digit matrix at $(A,R)=(a,-v)$, where $1+AR=-f$. Write $HH^{\mathsf T}=\left(\begin{smallmatrix}P&D\\D&C_0\end{smallmatrix}\right)$ and $s=af^4-v$. Then

$$
 PC_0-D^2=1,\qquad sD+C_0=Pf^4,\qquad sP+2D=T(a,-v).
$$

All six digits are positive. Their Gram entries satisfy $P\ge233$, $0\le D<P$, $0<s<P$ and $a^8f^{12}\le16P$. The least possible $P$ is the squared row norm $13^2+8^2=233$ for six ones. The other inequalities follow by expanding at $a=2+x,\ f=1+y$, with $x,y\ge0$, and checking the coefficients. [Lean theorems §§ Polynomial and Bounds](../lean/PellThirteenWords.lean) · [Independent symbolic identities](../scripts/benchmark_thirteen_words.gp)

## Why changing the integer part cannot evade the exclusion

In a benchmark row $U=13\cdot29^b=tP+D$, where $t=\lfloor\sqrt m\rfloor$, $U^2+1=mP^2$ and $U^3\le13^3P^4$. Its Gram equation gives $P\mid 2tD+C_0$. Subtract $sD+C_0=Pf^4$. Since $PC_0-D^2=1$, the new divisibility implies $P\mid2t-s$. Also $t^3\le13^3P$ and $P^2\ge233^2>26^3$, so $0\le2t<P$. As $0<s<P$, this forces $2t=s$. Reduction modulo two shows that $s$ is even exactly when $a$ and $v$ are both even. The forced trace is $2U=T(a,-v)$ for every permissible choice of $t$. [General benchmark convergent](51-short-negative-pell-periods.md) · [Lean theorems force_center and benchmark_trace](../lean/PellThirteenWords.lean)

Note 64 excludes every signed pair with both coordinates nonzero at 483. At 227 the same direct projection sieve also excludes all nonzero even magnitudes through $L=135{,}270{,}438$ in both coordinates, for either sign. If $|A|,|R|>L$, they are at least $L+2$. The positive and opposite-sign height bounds in Note 64 give

$$
 |T(A,R)|>(L+2)^{41}-16(L+2)^{39}>26\cdot29^{227}.
$$

The mod-4 parity check and the mod-7 exclusion at $R=0$ pass at both indices. Thus the sole signed integral point at 227 is also the boundary point $(0,26\cdot29^{227})$. This completes the two period-thirteen exclusions. [Signed sieves at both indices](../scripts/benchmark_trace_483.py) · [Kernel-checked endpoint](../lean/PellTraceExterior.lean)

## A genuine period and a prime denominator

For positive even $a,v$, set $t=s/2$, $m=t^2+f^4$, and $U=tP+D$. The identities above give $U^2+1=mP^2$. The inequalities $f^4<2t+1$ and $af^3-1<2t$ give $t=\lfloor\sqrt m\rfloor$ and make $2t$ the unique largest period digit. The matrix of the half-word, its reverse and $2t$, conjugated by $C(t)$, is $\left(\begin{smallmatrix}U&mP\\ P&U\end{smallmatrix}\right)$. Its positive fixed point is $\sqrt m$. This proves that the displayed positive continued fraction is the ordinary one, and that its period is minimal. Moreover $2(t+1)\le af^4$ and $U<(t+1)P$. Together with $a^8f^{12}\le16P$, these give $a^5U^3<2P^4$, which clears the relative size test. [Lean period matrix and size_control](../lean/PellThirteenWords.lean)

There is a complete classification of integer parts for these six digits even without the size cutoff. Modulo two the first row of $H$ is $(1,a)$, by the four-digit product, so $P\equiv1+a\bmod2$. Odd $a$ gives even $P$ and odd $s$, which is incompatible with $P\mid 2t-s$. For even $a$, all possible doubled integer parts are exactly

$$
       2t=s+hP,\qquad h\ge0,\quad h\equiv v\bmod2.
$$

Necessity follows from $0<s<P$ and the parity of $s$. Conversely set $m=t^2+f^4+hD$. The same Gram equation gives $(tP+D)^2+1=mP^2$. Since $f=av-1\ge v$ and $a\ge2$, we have $f^4\le s$. With $0\le D<P$ this gives $0<m-t^2\le2t$. The largest half-digit $af^3-1$ is at most $s$, with equality only at $(a,v)=(2,1)$, where $h$ must be odd. Thus $2t$ is strictly larger than all the other digits. As above, the period matrix fixes $\sqrt m$ and the period is minimal. Exactly $h=0$ meets the size cutoff, which requires both parameters even.

At $(a,v)=(2,32)$, $P=1000748257485973328476121$ is prime,
$m=248155291925986=2\cdot38273\cdot3241910641$ is squarefree, and
$U=15764732759397005138506267902945$. The unit $U+P\sqrt m$ is the fundamental unit of the maximal order. It has $U\equiv27\bmod29$, so it misses the prescribed trace. The arithmetic replay tests 768 half-words, reconstructs the first two permitted continued fractions for each of the 384 pairs with even $a$, and verifies that precisely 192 of the centers meet the cutoff. [PARI/GP controls](../scripts/benchmark_thirteen_words.gp)
