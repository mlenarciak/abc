# Which square removals still give integral simplest quartics?

Let $U$ be positive and odd. Write

$$
 N=U^2+1=mg^2,\qquad m=Df^2,\qquad D\text{ squarefree},\qquad f,g>0.
$$

Put $K=\mathbf Q(\sqrt D)$, $\varepsilon=U+\sqrt N$, and

$$
 L_m=K\left(\sqrt{2\sqrt m\,\varepsilon}\right),\qquad
 F_T(X)=X^4-TX^3-6X^2+TX+1.
$$

**Theorem.** Suppose $\varepsilon$ is the fundamental unit of $K$ greater than one at the indicated real embedding. Then $L_m$ is the splitting field of $F_T$ for some **integer** $T$ if and only if $g$ is a square. When it is, $T=\pm4U$ works.

By [Note 12](12-supported-pell-units.md), the hypothesis holds for every $U=13^i29^j$ with $i,j\ge0$. This excludes *every* integral parameter after removing $g=p$ prime, even if $13$ and $29$ are both squares modulo $p$ or $p$ still divides $m$. No lower bound on $p$ enters. A rational parameter from a Gaussian quotient need not be integral. This distinction leaves the original moving-square problem open.

## Comparing the fields

We have $D\equiv2\bmod 8$ and $g,f$ odd, since $U^2+1\equiv2\bmod8$. For $C=2\sqrt m\,\varepsilon$ the norm is $4m$, a nonsquare, so $[L_m:K]=2$. The nonidentity automorphism of $K$ extends by $\sqrt C\mapsto2\sqrt m/\sqrt C$. Squaring this lift negates $\sqrt C$. Hence $L_m$ is cyclic quartic, with unique quadratic subfield $K$. A defining polynomial is $X^4-4gmX^2+4m$.

For the other field, set $\Delta=T^2+16$. Dividing $F_T$ by $X^2$ gives the quadratic $y^2-Ty-4$ for $y=X-X^{-1}$. If $\Delta$ is square, factoring $16=(\sqrt\Delta-T)(\sqrt\Delta+T)$ leaves only $T=0,\pm3$. Their splitting fields are quadratic, respectively $\mathbf Q(\sqrt2)$ and $\mathbf Q(\sqrt5)$ for either sign of 3.

Otherwise let $y_\pm=(T\pm\sqrt\Delta)/2$ and $A_\pm=y_\pm^2+4$. As $A_+A_-=4\Delta$, the splitting field is $\mathbf Q(\sqrt\Delta,\sqrt{A_+})$. The same norm and order-four argument shows that its unique quadratic subfield is $\mathbf Q(\sqrt\Delta)$. For these normal extensions an isomorphism implies equality inside a common algebraic closure.

Equality forces $\Delta=DV^2$ for a positive integer $V$ by squarefreeness of $D$. Its 2-adic valuation is odd, ruling out $T$ odd or twice an odd integer. Then $4\mid V$ as well. The sign of $T$ is immaterial by $X\mapsto-X$. We obtain

$$
 |T|=4t,\quad V=4w,\quad t^2+1=Dw^2,\quad t,w>0\text{ odd}.
$$

With $\eta=t+w\sqrt D$ we have $y_+=2\eta$ at $T=4t$ and $A_+=8w\sqrt D\,\eta$. The two radicands over $K$ can therefore be taken to be $2w\sqrt D\,\eta$ and $2f\sqrt D\,\varepsilon$.

Every such $\eta$ is a positive odd power $\varepsilon^n$ by the fundamental-unit hypothesis and its norm. Hence their ratio is a square in $K$ precisely when $wf$ is. This is equivalent to equality of the two quadratic extensions by squaring $a+b\sqrt C$, $a,b\in K$. A rational number square in $K$ is either a rational square or $D$ times a rational square. The second case has odd 2-adic valuation and cannot hold for $wf$.

Write

$$
 \varepsilon^n=U_n+S_n\sqrt N,\qquad
 S_0=0,\quad S_1=1,\quad S_{n+2}=2U S_{n+1}+S_n .
$$

Since $w=gfS_n$, the exact arithmetic test is whether **$gS_n$ is square for some odd $n$**.

## A Jacobi-symbol proof of the test

The argument uses the symbol descent in [Chen and Voutier, Lemma 2.9(iii) and the proof of Lemma 2.10](https://arxiv.org/pdf/1401.5450#page=14). It proves a slightly more general statement for the recurrence. If $g$ is any positive odd integer supported on primes dividing $N$, then

$$
 (\exists\,n>0\text{ odd},\ gS_n\text{ square})\ \Longleftrightarrow\ g\text{ square}.
$$

For coprime odd $a,b$ the Jacobi symbol $(S_a/S_b)$ equals one. Indeed $S_{2j+1}\equiv1\bmod4$, since the even terms are even. The two indices can therefore be interchanged by quadratic reciprocity. For $a>b$, reduction in the free quadratic algebra modulo $S_b$ gives $\varepsilon^{2b}\equiv-1$ because $U_b^2-NS_b^2=-1$. Also $\varepsilon^{-r}=-\bar\varepsilon^r$ has second coordinate $S_r$ for odd $r$. Thus

$$
 S_a\equiv-S_{|a-2b|}\pmod{S_b}.
$$

The sign has symbol one, the new index is odd, coprime to $b$ and smaller than $a$, and descent ends at an index one. This argument also proves the terms are coprime.

If $g$ is nonsquare choose a prime of odd valuation in $g$. By the Chinese remainder theorem choose $r>0$ nonsquare modulo that prime and congruent to one at every other prime of $2ng$. Then $(r/g)=-1$ and $(r,n)=1$. At each $\ell\mid g$, binomial expansion gives $S_r\equiv rU^{r-1}\bmod\ell$. The second factor is a nonzero square there. Reciprocity and the descent give

$$
 \left(\frac{gS_n}{S_r}\right)
   =\left(\frac{S_r}{g}\right)\left(\frac{S_n}{S_r}\right)
   =\left(\frac r g\right)=-1.
$$

This rules out a square. Conversely $S_1=1$ suffices for square $g$. The recurrence argument needs no fundamentality assumption. That assumption allows it to test *all* integral field parameters.

There is an independent short check. A square $gS_n=y^2$ gives $U_n^2+1=my^4$. The fundamental solution of $X^2+1=mZ^2$ is $(U,g)$, since any smaller one would give a smaller unit in $K$. [Chen and Voutier, Lemma 2.10](https://arxiv.org/pdf/1401.5450#page=15) forces $g$ square. This applies with all square factors of $m$ retained.

## A prime distinguishing the two fields

Suppose $p$ is an odd prime with $p^2\mid N$ and $p\mid n$ for an odd positive $n$. Write $P=p^{v_p(n)}$ and $h=n/p$. Then some prime $q$ satisfies

$$
 q\ge4P+1,\qquad q\nmid NS_h,\qquad v_q(S_n)\text{ odd},
 \qquad q\equiv1\bmod4,\qquad q\equiv (N/q)\bmod P.
$$

For the proof put $M=U_h^2+1=NS_h^2$. The quotient $H=S_n/S_h$ is the $p$-th term with parameter $U_h$ because $\varepsilon^h=U_h+S_h\sqrt N$. Thus

$$
 H\equiv pU_h^{p-1}\pmod M,\qquad H\equiv p\pmod{p^2}.
$$

The second congruence uses $p^2\mid M$ and Fermat's theorem. The Jacobi test at parameter $U_h$ shows $H/p$ is nonsquare. Every prime $q\mid H/p$ is odd, differs from $p$, and avoids $M$ by the first congruence. It is $1\bmod4$ by $U_n^2+1=NS_n^2$. In the residue field with a square root of $N$ adjoined, $\rho=\varepsilon/\bar\varepsilon$ has order dividing $n$ but not $h$. Indeed $\rho^k=1$ exactly when $q\mid S_k$. Its order contains $P$ and divides $q-(N/q)$ by Frobenius.

A split prime is at least $4P+1$. Every nonsplit prime is $2P-1\bmod 4P$. If all odd-valuation primes are nonsplit, their number is even as $H/p\equiv1\bmod p$ and each factor is $\pm1\bmod p$. The second distinct one is then at least $6P-1$.

Such a $q$ ramifies in the splitting field at $T=4U_n$. The radicand $2gf S_n\sqrt D\,\varepsilon^n$ over $K$ has odd valuation above $q$, since $q\nmid2N$. In $L_m$ the radicand is a unit at the same odd primes. This is a new prime of $S_n$ **outside** $N$. It supplies no prime divisor of $m$.

## Scope of verification

* [PellLucasSymbols.lean](../lean/PellLucasSymbols.lean) proves the Jacobi descent, the CRT test for arbitrary supported $g$, and the existence of an exterior odd-valuation prime for any nonsquare odd-index coefficient.
* [PellLucasRank.lean](../lean/PellLucasRank.lean) proves the order test in both Frobenius cases and the $4P+1$ bound with $p^2\mid N$. The field comparison and its ramification interpretation above are written proofs.
* [Python](../scripts/pell_quartic.py) checks 9,576 coprime odd index pairs and exact prime-power residues. [PARI/GP](../scripts/pell_quartic.gp) compares nine pairs of number fields, verifies the maps for positive cases, and checks the degenerate parameters separately.

| Control | Conclusion |
|---|---|
| $U=13\cdot29^3$, $N=2\cdot80420113\cdot25^2$ | Removing $25^2$ works at $T=\pm4U$. Removing $5^2$ fails for every integer $T$. |
| $U=43$, $N=74\cdot5^2$ | $S_5=5\cdot461\cdot23741$. At $T=4U_5$ the ratio of field discriminants to that of $L_{74}$ is $(461\cdot23741)^2$. |
| $b=1{,}104{,}611=227+256\cdot4314$, $U=13\cdot29^b$ | $v_{233}(N)=2$, both fixed primes are squares modulo 233, and $S_{233}\equiv5233\cdot66173\bmod 66173^2$. The prime 233 fails the benchmark size condition. |
| $U=13\cdot266705269$, $p=3229937$ | The substituted base meets the size condition. At $n=45p$, $q=290694329$ has valuation one in $S_n$. This changes the base of the benchmark. |
| $U=13\cdot679$, $g=677$, $m=170$ | Here $\varepsilon=(13+\sqrt{170})^3$. The smaller field has parameter $T=52$. This shows why the fundamental-unit hypothesis matters. |
