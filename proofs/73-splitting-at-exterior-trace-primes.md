# Splitting at exterior trace primes

Let $U=13\cdot29^{739}$, $T=2U$, and $N=U^2+1$. On either nonaxial signed integral trace word set $F=1+AR$, $2t=AF^4+R$, $m=t^2+F^4$, and $N=mP^2$. The coordinates $A,R$ are even. Write $|F|=13^e29^j W$ with $W$ coprime to $13\cdot29$, and let $w$ be the positive squarefree part of $W$. Every prime of $F$ splits completely in an explicit totally real cyclic quartic field. On the branch $29\mid F$, at least one exterior prime occurs to odd multiplicity and is a quadratic nonresidue modulo 61. The statements allow composite $P$ and both signs of $F$. [Signed multiplicity bounds](72-exterior-multiplicities-at-739.md) · [Earlier quadratic splitting](63-the-period-nine-trace.md#the-shifted-quadratic-and-the-primes-of-f)

## Two characters of the exterior squareclass

The valuation at 29 and the parity of the valuation at 13 are given by

$$
 (-1)^e=\left(\frac w5\right),\qquad
 (-1)^j=\left(\frac w{61}\right),\qquad
 \left(\frac{610}{w}\right)=1.
$$

Indeed $5,61$ divide $N$ to exponent one and therefore divide $m$. The identity $(1+At)^2-mA^2=F$ and $4m\equiv R^2\pmod F$ show that $F$ is a nonzero square at both primes. The symbols of $(13,29)$ are $(-1,+1)$ at 5 and $(+1,-1)$ at 61. Both primes are $1\bmod4$, so either sign of $F$ gives the same characters. Since $A+R\equiv T\equiv2\pmod4$, one of the even coordinates is divisible by four and $F\equiv1\pmod8$. Thus $(2/w)=(-1)^{e+j}$, giving the third identity by quadratic reciprocity.

[The signed 29-adic certificate](69-reciprocity-on-the-trace-words.md) gives $j\in\{0,1\}$. Hence $29\mid F$ occurs precisely when $(w/61)=-1$. On that branch some prime of $W$ of odd valuation has symbol $-1$ at 61. An odd $e$ likewise requires such a prime with symbol $-1$ at 5, possibly a different one. If $W$ is a square then $e$ is even, $j=0$, and $F$ is a positive square by $F\equiv1\pmod8$. The squareclass $w=31$ is excluded although 31 splits in $\mathbf Q(\sqrt N)$. On the positive branch with $j=1$, the least $w$ passing the three character tests and quadratic splitting at each of its primes is 389 for even $e$ and 17 for odd $e$. On the negative branch these minima are 11 and 7. These are lower bounds obtained from necessary tests.

## Complete splitting in a quartic field

Put $K=\mathbf Q(\sqrt m)=\mathbf Q(\sqrt N)$, $\epsilon=U+P\sqrt m$ and $\alpha=2\sqrt m\,\epsilon$. The field

$$
 L_m=K(\sqrt\alpha)=\mathbf Q\bigl(\sqrt{2m+2t\sqrt m}\bigr)
$$

is cyclic of degree four over $\mathbf Q$. To verify the equality put $\lambda=t+\sqrt m$, $\gamma=1+A\lambda$. Their norms are $-F^4$ and $F$. The [word power identity](67-alternating-power-pell-words.md#an-integral-power-and-the-full-appell-identities) gives $\epsilon=\lambda/\bar\gamma^4$. Thus the two radicands differ by a fourth power in $K$, and the second square root generates $K$ within its field since $t\ne0$. Indeed $t=0$ would make $m$ square, whereas $mP^2=U^2+1$ lies strictly between consecutive squares. The norm of $\alpha$ is $4m$, a nonsquare in $\mathbf Q$, so $\alpha$ is a nonsquare in $K$. Its two conjugates are positive. Conjugation of $K$ lifts by $\sqrt\alpha\mapsto2\sqrt m/\sqrt\alpha$ and its square negates $\sqrt\alpha$. This proves cyclicity and total reality.

Take $q^a\Vert F$. Then $q$ is odd, $2t\equiv R\not\equiv0\pmod q$, and the two roots of $m$ lift to $\sqrt m\equiv\pm t\pmod{q^{4a}}$. The [shifted identities](67-alternating-power-pell-words.md#two-shifted-valuation-identities) give $2U\equiv R-R^{-1}$ and $P\equiv1+R^{-2}\pmod{q^{4a}}$. At the positive choice $+t$, $\epsilon\equiv R$ and $\alpha\equiv R^2\pmod{q^{4a}}$. At the choice $-t$, $\alpha\equiv1\pmod{q^{4a}}$, since the two values multiply to $4m\equiv R^2$. Each is a nonzero square modulo the odd prime $q$, so Hensel lifting splits both primes of $K$ in $L_m$. This argument includes $q\mid P$ and the case $R^2\equiv1\pmod q$, where the two radicand values coincide modulo $q$.

There is also a test in the fixed field $L_N=K(\sqrt{2\sqrt N\,\epsilon})$. Its radicand is $P\alpha$. Write $P=q^sP_0$ with $q\nmid P_0$. At each prime of $K$ over $q$, the local extension is given by adjoining $\sqrt P$. It ramifies for odd $s$. For even $s$ it splits when $(P_0/q)=1$ and is unramified quadratic when $(P_0/q)=-1$. In particular when $q\nmid P$, either root $r$ of $r^2-Tr-1=0\pmod q$ determines the character of the unknown square divisor by

$$
                (P/q)=\left(\frac{1+r^2}{q}\right).
$$

Indeed $r=U+v$ with $v^2=N\pmod q$, and $1+r^2=2v(U+v)$ is a value of the fixed radicand. The other root is $-1/r$ and gives the same symbol. For prime $P$, [the signed height bounds](72-exterior-multiplicities-at-739.md) give $P>|F|$, so this formula applies to every prime of $F$.

## A Gaussian character from the fixed trace

For $q\mid F$, $q\nmid P$, put $n=q-(-1/q)$ and $c(x)=(x+i)/(x-i)$ in $\mathbf F_q[i]$. The norm-one group is cyclic of order $n$, divisible by four. Then

$$
                       c(U)^{n/4}=(P/q).
$$

Indeed [Note 72's Gaussian factorization](72-exterior-multiplicities-at-739.md) gives $U+i=(t+iF^2)\pi^2$ with $\pi\bar\pi=P$. The quotient of $t+iF^2$ by its conjugate is already one modulo $q^{2v_q(F)}$. Thus $c(U)=(\pi/\bar\pi)^2$ modulo $q$. In the split Gaussian algebra the quadratic characters of the ratio and product of the two components of $\pi$ agree. In the inert case $\bar\pi=\pi^q$, giving $(\pi/\bar\pi)^{(q+1)/2}=(P/q)$. This evaluates the sign without choosing a square root of $N$. At the benchmark $U$ its values at $q=7,31$ are $-1,+1$, respectively.

Put $J(x)=(x^2-1)/(2x)$, so $c(x)^2=c(J(x))$ wherever these expressions are defined. For $q\nmid2N$ with $N$ a square modulo $q$, the two roots $r=U\pm\sqrt N$ satisfy $c(r)^2=c(U)$. Every torus element $z\ne1$ has Cayley parameter $i(z+1)/(z-1)\in\mathbf F_q$. Hence a second halving exists exactly when $1+r^2$ is a square, since $J(x)=r$ has roots $r\pm\sqrt{1+r^2}$. The equation $J(J(x))=b$ clears to the simplest quartic polynomial $x^4-4bx^3-6x^2+4bx+1$. In characteristic zero take $r=b+\sqrt{b^2+1}$ and $x=r+\sqrt{1+r^2}$. Then $J(x)=r$. For $b=U$ one has $r=\epsilon$ and $1+r^2=2\sqrt N\,\epsilon$, so $x$ generates $L_N$. For $b=t/F^2$ one has $r=\lambda/F^2$ and $1+r^2=2\sqrt m\,\lambda/F^4$, giving $L_m$. The two polynomial parameters are $4U$ and $4t/F^2$. The fields coincide precisely when $P$ is a square in $K$. [A. Hoshi, §1, formula (1)](https://arxiv.org/abs/1004.1960)

As a strict splitting control, the word $A=R=2$ gives $F=5$, $t=626$, $m=392501$. Here $5\mid P$ and 5 splits completely in $L_m$. The prime 7 splits in $K$ but the cofactor quartic radicand is $5\bmod7$ at $\sqrt m\equiv2$, a nonsquare. Existence of a nonaxial integral word at the exact 739 trace remains open. [Integer and character replay](../scripts/benchmark_trace_quartic_splitting.py)
