# Pell-unit forms on the Gaussian prime lattice

Put $x=29^b$, $N=13x$, and suppose an odd prime $p$ satisfies $p^2\mid N^2+1$. Choose $p=r^2+s^2$ with $r\equiv Ns\pmod p$. For any integers $a,c$ with $m=a^2+c^2>0$, put $U=ar+cs$ and $V=as-cr$. Then $p\mid U-NV$ and $U^2+V^2=mp$. The two coordinate estimates below trade direction norm $m$ against the lower bound for $|V|$. [Lean proofs](../lean/GaussianPellTower.lean)

| Form | Permitted direction norm | Conclusion |
|---|---|---|
| Quartic, every integer $N\ge4$ with the stated square divisibility | $2m^2\le p$ | $p^3\le32N^2\lvert V\rvert^4$ |
| Quintic, $N=13\cdot29^b$, $b\ge1$ | $16N^2m^5\le g^2p^3$ | $gp^4<9N^2\lvert V\rvert^5$ |

In the quintic row $g$ is any positive common divisor of $V$ and $2N$ coprime to $p$, including $g=1$. At the critical scale $p\asymp x^{3/4}$, the quartic admits $m$ up to a constant times $x^{3/8}$ and gives $|V|\gg x^{1/16}$. The unweighted quintic admits $m$ up to a constant times $x^{1/20}$ and gives $|V|\gg x^{1/5}$. On every exceptional benchmark row $b=227+256j$, $p^4\ge x^3$, the quintic applies to both $m=1$ and $m=2$, since $(16\cdot169\cdot 2^5)^4<29^{227}$. Thus the bound $|V|>(x/1521)^{1/5}$ applies separately to $r,s,r+s,r-s$ in absolute value.

## The recurrence and the distinguished odd forms

Write $\omega^2=N^2+1$, $e=N+\omega$, $z=U-NV+V\omega$, and define $H_{D,t}+G_{D,t}\omega=e^t z^D$. For $D\ge1$ and $t\ge0$, lattice divisibility gives $p^{D}\mid H_{D,t}$ and $p^{D-1}\mid G_{D,t}$. Indeed multiplication by $z$ raises both exponents by one, using $p^2\mid N^2+1$. Multiplication by $e$ preserves the two exponents. The cubic is $G_{3,1}=U^3+3UV^2-2NV^3$. For the quartic, the identity
$$
G_{4,1}=(U^2+V^2)^2+4V^2(U-NV)^2
$$
gives strict positivity. Divisibility by $p^3$ therefore gives the sharper intermediate inequality $p^2(p-m^2)\le4V^2(U-NV)^2$. The quintic is
$$
G_{5,2}=2NU^5+5U^4V+10U^2V^3-10NUV^4+(4N^2+1)V^5.
$$
It is nonzero at every nonzero integral pair for $N=13\cdot29^b$, including $b=0$. The separate quintic proof uses its discriminant in $N$ and the absence of projective roots of $5U^4+10U^2V^2+V^4$ modulo 13 and 29. The coordinate bound uses $b\ge1$.

For **every** $k,b\ge1$ set $d=2k+1$ and $G=G_{d,k}$. Then $G\ne0$ at every nonzero integral pair. For $g=1$, or for a positive $g\mid 2N$ coprime to $p$ satisfying $g\mid U$ when $k$ is odd and $g\mid V$ when $k$ is even, one has
$$
 8(2N+1)^{2k-2}m^{2k+1}\le g^2p^{2k-1}
 \quad\Longrightarrow\quad
 3^{2k+1}g p^{2k}<(4|V|)^{2k+1}(2N+1)^k.
$$
Indeed $e^{-1}=\omega-N$. Modulo $g$, setting $U=0$ gives $e^kz^d=V^d e^{-(k+1)}$. Setting $V=0$ gives $e^kz^d=U^d e^k$. Both $e^2$ and $e^{-2}$ have their $\omega$-coefficient divisible by $2N$. This proves $g\mid G$ in the indicated parity cases. More generally the real estimate applies whenever $g p^{2k}\le |G|$ is established independently. For fixed $k,m$ and $g=1$, as $p\to\infty$ with $\log p/\log x\to1$ the radius condition eventually holds and $|V|\ge p^{k/(2k+1)-o(1)}$. This limit keeps $k$ fixed before increasing it.

To prove odd-degree nonvanishing, a zero would make $e^kz^d$ equal to its conjugate. Writing $w=z/\bar z$ gives a norm-minus-one element $\eta=(-1)^k e w$ with $\eta^d=e$. Its trace $t$ is rational and solves the monic Lucas polynomial equation $L_d(t)=2N$, where $L_0=2$, $L_1=t$, $L_{n+2}=tL_{n+1}+L_n$. Thus $t$ is a positive integer dividing $26\cdot29^b$. If $29\mid t$, then $v_{29}(L_d(t)/t)=v_{29}(d)$ by the Lucas recurrence and composition, yet $L_d(t)/t>t^{d-1}$ exceeds $26\cdot29^{v_{29}(d)}$. Otherwise $t\in\{1,2,13,26\}$. The periods modulo $4,13,29$ exclude these four traces at every odd index. The difference of the two real embeddings gives the identity
$$
 2\omega\, G_{d,k}
 =e^k(U+e^{-1}V)^d+(-1)^k e^{k+1}(V-e^{-1}U)^d,
 \qquad \omega=\sqrt{N^2+1}.
$$
It yields the stated coordinate inequality by bounding the first summand using $U^2+V^2=mp$ and the radius hypothesis. [Divisibility, Lucas obstruction and real estimate](../lean/GaussianPellTower.lean)

## Controls

At the actual square hit $j=176$, $p=61$, the quartic radius contains 16 primitive directed pairs, counting opposites separately. The cubic radius $8m^3\le p$ contains four. This prime is below exceptional size on that row.

Two deformations distinguish the zero loci. With $n=6786$, $p=n^2+1=46049797$ and $N=(n^3+3n)/2$, evaluation at $(n,1)$ gives $G_{3,1}=0$, $G_{4,1}=p^3$, $G_{5,2}=p^4$. With $t=78$, $p=t^4+3t^2+1=37033309$, $N=(t^5+5t^3+5t)/2$ and $(U,V)=(t^2+1,-t)$, one has $4(N^2+1)=p^2(t^2+4)$, $p^4\ge (N/13)^3$ and $16N^2\le p^3$. At this pair $G_{5,2}=0$, $G_{3,1}=p^2$, $G_{7,3}=p^6$, and $9N^2|V|^5<p^4$. Here $N/13$ has prime factors outside $\{29\}$. These identities are checked by integer reduction in Lean. [Control certificates](../lean/GaussianPellTower.lean)
