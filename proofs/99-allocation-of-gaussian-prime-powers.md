# How prime-power allocations constrain a Gaussian divisor

Let $U=13\cdot29^n,\ u=\log U,\ F=U^2+1$, with $n\to\infty$. All logarithms are natural. Factor
$$
        U+i=\alpha\beta,\qquad
        A=\mathrm N\alpha,\quad B=\mathrm N\beta,\quad A B=F.
$$
Assume both $A$ and $B$ tend to infinity. Write $e_q=v_q(F)$ for $q\mid F$ prime, and set
$$
    \mu_q=\frac{e_q\log q}{\log F},\qquad f_q=\frac{v_q(A)}{e_q},
    \qquad
    V=\sum_{q,q'\mid F}\mu_q\mu_{q'}|f_q-f_{q'}|.
$$
Thus $V$ is the mean absolute difference of the fractions assigned to $\alpha$, when a prime is drawn twice independently with these weights. The value is unchanged by interchanging the factors. One has $0\le V\le1/2$, since $|x-y|\le x+y-2xy$ on the unit square.

**Theorem 1.** Put $\alpha=a+ib$. For any two independent real linear forms $L_1,L_2$ in two variables with fixed algebraic coefficients,
$$
                 \log\frac{A}{|L_1(a,b)L_2(a,b)|}
                         \ \le\ Vu+o(u).
                 \tag{1}
$$
The evaluated forms are nonzero eventually. The same bound holds with an additional finite sum of approximation terms on the left as specified in §2 below. All estimates are uniform along sequences satisfying the hypotheses, with ineffective errors.

For example, if $p^2\parallel F$, $p\to\infty$ and $\alpha$ is a Gaussian prime over $p$ dividing $U+i$, then only $f_p$ is nonzero and $f_p=1/2$. Thus $V=\mu_p(1-\mu_p)$. At the benchmark boundary $\mu_p\to3/4$, $V\to3/16$. The choice $L_1(x,y)=x,\ L_2(x,y)=y$ then gives $|ab|\ge U^{9/16-o(1)}$. If a large part of each prime power is assigned in the same proportion, the mean absolute difference can be smaller still.

## 1. Interpolation with all the prime powers

The components $a,b$ are coprime since $\alpha\mid U+i$. They are nonzero eventually, since a rational or purely imaginary primitive Gaussian integer is a unit. Put $c=a,\ d=-b,\ X=d/c$. Both $|c|,|d|=o(U)$, and $A\mid d-Uc$ by multiplying $U+i$ by $\bar\alpha$. Also $(A,c)=1$.

There is no fixed nonzero polynomial relation in $U,X$ on an infinite subsequence. Indeed the fixed-curve argument of [Note 98 §2](98-moving-prime-powers-in-pell-norms.md#2-coordinates-and-exclusion-of-fixed-curves) uses only
$$
  \gcd(c,d)=1,\qquad |c|,|d|=o(U),\qquad
  \gcd(F,d-Uc)\longrightarrow\infty
$$
in this situation. To check the only size issue, a rational function $X/U=z^j P(z)/Q(z)$ in $z=29^{(n-r_0)/k}$ has product of reduced numerator and denominator outside 29 comparable to $z^{\deg P+\deg Q}$, with fixed nonzero constants. Since the product here is at most $13|cd|=o(U^2)$, the sum of degrees is strictly less than $2k$. The residue argument gives $X=U(-U^2)^j$ for an integer exponent after renaming it, contrary to the sizes of $c,d$.

Let
$$
     J=\sum_{q,q'}\mu_q\mu_{q'}\min(f_q,f_{q'}),\qquad
     \Delta_q=\sum_{q'}\mu_{q'}\min(f_q,f_{q'}).
$$
List the positive fractions as distinct levels $0<t_1<\cdots<t_k\le1$, set $t_0=0$, $d_j=t_j-t_{j-1}$, $s_j=\sum_{f_q\ge t_j}\mu_q$, and put $P(x)=\sum_j d_j(s_j-x)_+$. As in [Note 98 §3](98-moving-prime-powers-in-pell-norms.md#3-simultaneous-conditions-at-moving-primes),
$$
 \sum_j d_j s_j^2=J=\sum_q\mu_q\Delta_q,\qquad
 P(x)+f_q x\ge\Delta_q,\qquad \int_0^1P(x)\,dx=J/2 .
 \tag{2}
$$
All three formulas follow by summing the increments up to the smaller of two levels and using $(s_j-x)_+\ge s_j-x$.

Use a polynomial rectangle of bidegree at most $(M,D)$ in $Z,Y$, with $M=D^3$. In the expansion in
$$
             (1+Z^2)^k Z^\nu (Y-Z)^l,\qquad \nu\in\{0,1\},
$$
kill all coefficients at $k< D P(l/D)$. The codimension is at most $D^2J+O(D)$ by the integral and monotonicity in (2). Every surviving term evaluated at $(U,X)$ has valuation at least $e_q D\Delta_q$ at $q\mid A$. Indeed $v_q(X-U)\ge e_q f_q$. For an integral polynomial $R$ of this space the integer $c^D R(U,X)$ is divisible by
$$
                 Q=\prod_{q\mid A} q^{\lceil e_qD\Delta_q\rceil},
       \qquad \log Q\ge D J\log F.
$$
Here $\Delta_q=0$ when $q\nmid A$. This choice of space is among finitely many for fixed $D$.

## 2. Local approximations

The following full form of (1) is useful. For an integer $b\ne0$ write $[b]_S=\prod_{v\in S}v^{v_v(b)}$. For each prime $v$ in an arbitrary fixed finite set $S$ containing 13 and 29, choose a finite family $\mathcal P_v$ of fixed polynomials
$R(Z;C,D')\in\overline{\mathbf Q}[Z,C,D']$
homogeneous of positive degree $d_R$ in the last two variables. Within a family assume pairwise coprimality over $\overline{\mathbf Q}(Z)$ as binary forms. At 29 assume additionally that their specializations at $Z=0$ are nonzero and pairwise coprime. Fix embeddings into the algebraic closures of the completions, with $v_v(v)=1$. Put
$$
  \mathcal L=\sum_{v\in S}\sum_{R\in\mathcal P_v}
       \frac{\max(0,v_v(R(U;c,d)))}{d_R}\log v .
$$
Then
$$
       \log |L_1(a,b)L_2(a,b)|-\mathcal L
              \ \ge\ J\log F-o(u).
       \tag{3}
$$
Since $2J=2(\log A)/(\log F)-V$, this gives (1) with $\mathcal L$ added on the left. All evaluated forms are eventually nonzero by the fixed-curve argument.

**Proof.** This uses the integer Subspace Theorem with algebraic coefficients at each place, [Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). At each finite place at most one polynomial contributes more than $o(u)$. For two forms use the homogeneous resultant and coprimality of $c,d$. Bézout identities for suitable powers of the two coordinates times the resultant show the minimum of the two valuations is at most that of the resultant plus $O(1)$. At 29 the latter is bounded by the condition at $Z=0$. Elsewhere it is $o(u)$ by (5) of Note 98, applied to a product of the finitely many field conjugates of the nonzero resultant polynomial after clearing denominators.

Work in the full rectangle, homogeneous of degree $D$ in $(C,D')$, with $Y=D'/C$. At infinity take $Z^i L_1(C,-D')^j L_2(C,-D')^{D-j}$ for $0\le i\le M,\ 0\le j\le D$. This gives average log absolute value $Mu/2 + D\log|L_1(a,b)L_2(a,b)|/2$. At a finite place use the form $R$ of largest positive valuation if one exists. After a fixed invertible linear change with coordinates $C_0,D_0$, make its coefficient of $D_0^{d_R}$ nonzero and, at 29, nonzero at $Z=0$. Use
$$
         Z^i C_0^{D-j}D_0^{j\bmod d_R} R^{\lfloor j/d_R\rfloor},
               \qquad 0\le i\le M-c_*D,\quad 0\le j\le D,
$$
where $c_*$ is a fixed positive integer at least the largest $Z$-degree of the forms. Otherwise use ordinary monomials. Each displayed product is triangular in $D_0$-degree $j$. To complete for each $j$, let $k_j\le c_*D$ be the $Z$-degree of its leading coefficient before multiplying by $Z^i$. Away from 29 fill with $Z^i C_0^{D-j}D_0^j$ for the indices below $k_j$ or above $k_j+M-c_*D$, through $M$. At 29 use the order at zero instead, which is zero. This last choice preserves exactly the total of the exponents of $Z$ at 29. At other finite places changes cost $O_D(1)$ since $v_v(U)=O(1)$.

In sum the monomial powers at finite places cancel $Mu/2$. The extra factors save at least $D\mathcal L/2-O((1+D^2/M)u)-o_D(u)$ on average. Here $\mathcal L=O(u)$ by the product formula for the fixed forms over a number field. Restrict to the subspace in §1, divide the integral vector by $Q$, and row-reduce as in [Note 98 §4](98-moving-prime-powers-in-pell-norms.md#4-the-fixed-places). The log cost of deleting one pivot position per place is at most $(M+O(D))u+O_D(1)$ in total. Indeed all factors other than powers of $Z$ are nonzero algebraic numbers of logarithmic height $O(Du)+O_D(1)$ over a fixed field. The power of $U$ cannot lower a value at infinity, and the sum of its losses is at most $Mu$ at finite places. Also $\log[Q]_S=o_D(u)$ by Note 98.

The cost from the codimension is at most $DJu+O(u)+o_D(u)$ per surviving row since $M=D^3$. The division saves at least $2DJu-o_D(u)$. The resulting average log product is at most
$$
          \frac D2\big(\log|L_1(a,b)L_2(a,b)|-\mathcal L-2Ju\big)
                   + O(u)+o_D(u).
$$
If (3) fails by a fixed positive proportion of $u$, take $D$ sufficiently large and fixed, then use the Subspace Theorem as in Note 98. The possible systems of linear forms on the integral coordinates are finite for each fixed $D$, and the height is at most $\exp(O_D(u))$. The resulting fixed polynomial relation is impossible. This proves (3).

## 3. Every representation of a cofactor

Let $F=g^2m$ with $g\to\infty$, and let
$$
             x^2+y^2=m,\qquad d_0=\gcd(x,y),\qquad
             T=\frac{\log m}{\log F},\quad T'=\frac{\log(m/d_0^2)}{\log F}.
$$
Neither $m$ nor the representation has to be primitive. Since $m\equiv2\bmod8$, the two coordinates are nonzero. Fix a nonempty finite set $\mathcal R$ of nonzero real linear forms in two variables with algebraic coefficients. Let $\Xi$ be a fixed nonzero squarefree integral homogeneous form, coprime to $X^2+Y^2$, and set
$$
             W=\min_{L\in\mathcal R}|L(x,y)|,\qquad
             Z_S=[\Xi(x,y)]_{\{29\}}\,[\Xi(x,y)]_{S\setminus\{29\}}^{1/2}.
$$
A nonzero constant $\Xi$ is allowed. All the indicated evaluations are eventually nonzero.

**Theorem 2.** Uniformly in the representation,
$$
   \log(W/Z_S)\ \ge\ \log d_0+\tfrac12(T')^2u-o(u)
                  \ \ge\ \tfrac12 T^2 u-o(u).
       \tag{4}
$$
If $x+iy$ is the Gaussian factor remaining after dividing $U+i$ by a Gaussian square of norm $g^2$, the last exponent improves to $T^2$. For a benchmark sequence with $g=p,\ \log p/u\to3/4$, (4) gives $1/32$ for *all* representations and $1/16$ for the indicated one. For example take
$$
 W=\min(|x|,|y|,|x+y|,|x-y|),\qquad
 \Xi(x,y)=xy(x^2-y^2).
$$
The same bound controls the entire 29-part of this product and half of its part at the other fixed primes at once. The result gives no positive power of $U$ if $T\to0$.

**Choice of a divisor.** For every odd $q\mid F$ there is exactly one prime above $q$ dividing $U+i$, since the imaginary component is one. Such $q$ split and the two choices are conjugate. Write $\nu_q,\nu'_q$ for the exponents in $x+iy$ at the chosen prime and the other prime respectively. Assign $v_q(g)+\nu_q$ copies of the chosen prime to $\alpha$ and $v_q(g)+\nu'_q$ to $\beta$. The single prime above 2 may be assigned to either side. Use units so that $\alpha\beta=U+i$. This gives
$$
                 \alpha\bar\beta=\zeta g(x+iy)
               \quad(\zeta\in\{1,-1,i,-i\}).
               \tag{5}
$$
Here $A,B\ge g$ as required. All finite choices of $\zeta$ can be treated separately. Write $z_q=2f_q-1$. Then
$$
        \sum_q\mu_q|z_q|=T',\qquad
        V=T'-\!\!\!\sum_{q,q':\,z_q z_{q'}>0}\!\!\!
                       \mu_q\mu_{q'}\min(|z_q|,|z_{q'}|).
$$
The first formula follows from $|\nu_q-\nu'_q|=v_q(m/d_0^2)$ for odd $q$, and $|z_2|=1$. The second follows by expanding $|z_q-z_{q'}|$. Put $t_\pm=\sum\mu_q(\pm z_q)_+$, so $t_++t_-=T'$. Since both arguments of the minimum are at most one,
$$
                  V\le T'-t_+^2-t_-^2\le T'-(T')^2/2.
                  \tag{6}
$$
In the special representation of Theorem 2 one has $d_0=1$ and all nonzero signs can be made the same by assigning the ramified factor accordingly. Thus $V\le T-T^2$.

**Archimedean contribution.** One has
$$
            \alpha\bar\beta=(U-i)\alpha^2/A .
$$
Fix a form $L$ in the minimum, absorbing the unit in (5) into the coefficients. Then $L(\operatorname{Re}\alpha^2,\operatorname{Im}\alpha^2)$ is a product of two independent real algebraic linear forms in $a,b$, since it is a nonzero combination of $a^2-b^2$ and $2ab$ with negative matrix determinant. On dividing this product by $A$, the absolute value is at most
$$
                    O_L\left(\frac{|L(x,y)|}{\sqrt m}+\frac1U\right)
$$
where the form on $x,y$ is the original one. By (3) the product divided by $A$ is at least $\exp(\mathcal L-Vu-o(u))$. Since $V\le1/2$, the term $1/U$ can be absorbed. In particular
$$
             \log W\ge \tfrac12\log m+\mathcal L-Vu-o(u).
             \tag{7}
$$

**Finite contributions.** Use $(C,D')=(a,-b)$ and write $\mathcal A(Z),\mathcal B(Z)$ for the two polynomial coordinates obtained by expanding
$$
            \zeta^{-1}(Z-i)(C-iD')^2=\mathcal A(Z)+i\mathcal B(Z).
$$
At the input $Z=U$ these coordinates equal $Ag(x,y)$ as a pair. At finite places other than 29, factor $\Xi$ into distinct linear factors over $\overline{\mathbf Q}$, and substitute $(\mathcal A(Z),\mathcal B(Z))$ into each one. The resulting quadratics in $C,D'$ are pairwise coprime over $\overline{\mathbf Q}(Z)$. Indeed the map is squaring in complex coordinates followed by an invertible linear map, so the two coordinates have no common projective zero. At each of the given primes their total contribution in (3) is at least half the valuation of $\Xi(x,y)$ times the log prime, up to $O(1)$. This also proves eventual nonvanishing by the fixed-curve argument.

At 29, use the linear factors over $\overline{\mathbf Q}$ of
$\Xi(\mathcal A(0),\mathcal B(0))$. They are distinct, since squaring ramifies only at the two isotropic directions, excluded by the condition on $\Xi$, and multiplication by $-i\zeta^{-1}$ permutes these directions. This polynomial agrees at the input with $\Xi(\mathcal A(U),\mathcal B(U))$ modulo $29^n$. As 29 divides neither $A$ nor $g$, the contribution at this place is at least
$$
                 \min\big(n,v_{29}(\Xi(x,y))\big)\log29-O(1).
$$
The case $v_{29}(\Xi(x,y))\ge n$ is impossible for large $n$, since (7) and $W\ll\sqrt m$ give $\mathcal L\le(1/2+o(1))u$. This proves $\mathcal L\ge\log Z_S-O(1)$, including the case of constant $\Xi$.

Substitute (6) into (7) and use $(\log m)/2=T'u+\log d_0+o(1)$. This even gives the coefficient $t_+^2+t_-^2$ in place of $(T')^2/2$ in (4). The second inequality follows from $T-T'=2\log d_0/\log F$ and $0\le T'\le T\le1$. This proves Theorem 2.

## 4. Signed exponents without a per-prime cutoff

For each odd $q\mid F$ let $\pi_q$ be the Gaussian prime over $q$ dividing $U+i$, with one choice of unit. Set $k_2=0$. Allow arbitrary integers $k_q$ with
$$
             \sum_{q\mid F}|k_q|\log q=O(u).
$$
In particular the ratios $k_q/e_q$ need not be bounded. Let $\rho$ be any nonzero Gaussian integer of norm $\exp(o(u))$, possibly depending on the row. Put
$$
  \omega=\rho\prod_{q\mid F,\ q\ne2}\pi_q^{k_q},\qquad
  \xi=\omega/\bar\omega,\qquad
  V_k=\sum_{q,q'\mid F}\mu_q\mu_{q'}
                 |k_q/e_q-k_{q'}/e_{q'}|.
$$
For $j\in\mathbf Z$ write $\xi_j=\xi((U-i)/(U+i))^j$. Assume that
$$
      \text{for each fixed }j\in\mathbf Z,\qquad H(\xi_j)\longrightarrow\infty,
           \tag{8}
$$
where $H$ is the multiplicative projective height in $\mathbf Q(i)$. Equivalently no $\xi_j$ is constant on an infinite subsequence, since there are finitely many Gaussian fractions of bounded height. For $\rho=1$ this just requires $\sum_q|k_q-je_q|\log q\to\infty$ for each fixed $j$, or equivalently that the minimum over $j$ tend to infinity. Indeed a minimizing $j$ is bounded by the total mass condition, and the valuations at conjugate primes have equal and opposite signs.

For a finite set $S'$ of places of $\mathbf Q$ including infinity, fix an embedding of the algebraic numbers at each place and a nonzero algebraic target $c_v$. Normalize $|q|_q=q^{-1}$, using ordinary complex modulus at infinity and $\log^+ x=\max(0,\log x)$.

**Theorem 3.** Under (8), the distances are eventually nonzero and
$$
               \sum_{v\in S'}\log^+(1/|\xi-c_v|_v)
                   \le V_k u+o(u).
                   \tag{9}
$$
A finite list of choices at each place is harmless. In particular one may compare the phases of two divisors by using the difference of their prime exponents. The exception in (8) matters. The phase $(U+i)/(U-i)$ is within $O(1/U)$ of 1 although its mean difference, ignoring the ramified factor and adjusting the unit, is $O(1/u)$.

**Proof.** Write $\xi=\alpha/\bar\alpha$ with $\alpha=a+ib$ a primitive Gaussian integer. Such a choice results by clearing rational denominators of $\omega$ and dividing by the gcd of its two coordinates. For odd $q\mid F$ write $l_q=v_{\pi_q}(\xi)$, and put $l_2=0$. At $q$ the two valuations of $\alpha$ are the positive and negative parts of $l_q$. We have
$$
      \sum_{q\mid F}|l_q-k_q|\log q=o(u),\qquad
      \log\mathrm N\alpha=\sum_{q\mid F}|l_q|\log q+o(u).
$$
For the second assertion, primes outside $F$ contribute at most $\log\mathrm N\rho$, and a primitive Gaussian integer has at most one factor over 2. Hence $\log \mathrm N\alpha=O(u)$. The mean absolute difference for $l_q/e_q$ is $V_k+o(1)$ by the triangle inequality.

We first verify that there is no fixed relation in $U,-b/a$. The coordinates are nonzero eventually by (8). As in §1, a relation would give $U=Cz^d$, $C=13\cdot29^{r_0}$, $z=29^{(n-r_0)/d}$, and $\xi=R(z)$ for a fixed rational function over $\mathbf Q(i)$ on an infinite subsequence. The identity $R\bar R=1$ holds as a rational function by conjugating coefficients. The polynomial $Cz^d+i$ is irreducible over $\mathbf Q(i)$ by Eisenstein at a prime over 13 on its reciprocal. Factor off its exact signed power $j$ and the opposite power of its conjugate. This gives
$$
             \xi_j=R_0(z),\qquad R_0\bar R_0=1
$$
where the numerator and denominator of $R_0$ are coprime to $1+C^2z^{2d}$ and both nonzero at zero. Choose them in $\mathbf Z[i][z]$ with no common polynomial factor.

By Bézout their values can share prime factors with $F$ only above a fixed finite set of rational primes. The logarithmic contribution of these primes to either value is $o(u)$, by (5) of Note 98 applied to the norms of the two polynomials with argument $z$ (use $P(Z/13)$ and index $(n-r_0)/d$). At 29 the valuations are bounded by the constant terms. Outside the support of $F$, all the valuations of $\xi_j$ cost $o(u)$ in logarithmic height by the hypothesis on $\rho$. Hence $\log H(R_0(z))=o(u)$, the complex absolute value being one. But for nonconstant $R_0$ it is $(\deg R_0)\log z+O(1)$ by the leading terms and the bounded gcd of the polynomial values. A constant contradicts (8).

To extend (3) set $z_q=l_q/e_q$, $f_q^\pm=(\pm z_q)_+$, and let $P_\pm,\Delta_q^\pm,J_\pm$ be as in (2) for the corresponding nonnegative fractions $f^\pm$. For each sign one has $P_\pm(0)=\sum_q\mu_q f_q^\pm=O(1)$ and $0\le\Delta_q^\pm\le P_\pm(0)$. This uniform bound, together with $s_j\le1$, suffices in (2) and in its grid count regardless of the largest fraction.

At the positive sign impose zero coefficients for $k< D P_+(l/D)$ in the Taylor expansion in $Z+i,Y+i$, and also impose the conjugate conditions. For the negative sign use $Z+i,Y-i$ and the conjugate with $P_-$ in place of $P_+$. The codimension over $\mathbf Q$ is at most twice the sum of the numbers of pairs $(k,l)$, hence at most $D^2(J_++J_-)+O(D)$. These expansions have integral Gaussian coefficients for an integral polynomial. At $\pi_q$ with $l_q\ne0$, $U+i$ has valuation $e_q$ and $q\nmid a$. At $Y=-b/a$ the two expressions $Y+i,Y-i$ are $i\alpha/a,-i\bar\alpha/a$ respectively. Therefore the valuation of the relevant expression is $|l_q|$. The same divisibility for a rational integer follows with $\Delta_q^++\Delta_q^-$ in place of $\Delta_q$. For $l_q=0$ the required valuation is zero. In (3) use $J_++J_-$ in place of $J$. All size estimates remain valid since the log height is $O(u)$. Now
$$
    2(J_++J_-)=2\sum_q\mu_q|z_q|-V_k+o(1),
$$
by expanding $|z_q-z_{q'}|$ with the two signs.

At infinity, if $|c_\infty|=1$, use the real algebraic linear form proportional to $(a+ib)-c_\infty(a-ib)$ and any independent real algebraic companion bounded by $O(\sqrt{\mathrm N\alpha})$. Otherwise the distance costs $O(1)$. At finite places use the analogous linear form, whose valuation is at least that of $\xi-c_v$ because $\bar\alpha$ is integral. Apply the extended (3), enlarging the finite set by 13 and 29 with empty families as necessary. This proves (9).

## 5. Extension to integers almost supported on a fixed set

The three theorems extend to positive odd integers $U\to\infty$ such that, for a fixed finite set $S$ of primes,
$$
    \log(U/[U]_S)=o(u),\qquad U\ne w^j\qquad(w\in\mathbf Z,\ j\ge3\text{ odd}).
    \tag{10}
$$
In §2 require nonvanishing and pairwise coprimality upon specialization at $Z=0$ at each $q$ with $\limsup v_q(U)/u>0$. For (4), take any $S_+\subseteq S$ with $\liminf v_q(U)/u>0$ at each $q\in S_+$. Replace $Z_S$ there by
$$
             Z_S=[\Xi(x,y)]_{S_+}\,[\Xi(x,y)]_{S\setminus S_+}^{1/2}.
$$

We use the integer Subspace Theorem with algebraic coefficients at each place [Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). In particular, if $z\to\infty$ satisfies $\log(z/[z]_S)=o(\log z)$ and $P$ is a fixed nonzero rational polynomial, then at any fixed prime $q$
$$
      v_q(P(z))\log q=o(\log z)
      \quad\text{if }P(0)\ne0\text{ or }v_q(z)=o(\log z).
      \tag{11}
$$
Indeed after clearing coefficients take the vector of nonzero terms of $P(z)$. Coordinate forms at $S\cup\{q,\infty\}$ give a product $z^{o(1)}$. If the constant term is present, replace it at $q$ by the sum of all terms. A violation would give a fixed dependence among distinct powers of $z$ infinitely often. The one-term case is immediate, and one may factor out a power of $z$ if its valuation is negligible. The same estimate for algebraic coefficients follows by taking a field norm after clearing denominators.

To treat all cases use the signed expansion of §4. We check the fixed-curve argument for its primitive $\alpha=a+ib$. First, $ab\ne0$ eventually by (8). Suppose there is a fixed relation in $U,-b/a$ and pass to a geometrically irreducible component with infinitely many rational points. It is defined over $\mathbf Q$, since a distinct conjugate would intersect it only finitely often. On the smooth projective normalization the first coordinate is a nonconstant rational function $Z$ taking integral values at infinitely many rational points. Siegel's theorem [Javanpeykar, Theorem 4.6.4](https://www.math.u-bordeaux.fr/~ybilu/algant/documents/PhD_theses/Javanpeykar.pdf#page=97) implies genus zero, and a rational point gives a rational parameter.

We claim that $Z$ has at most two distinct geometric zeros and poles in total. Write $Z=P(s,t)/Q(s,t)$ for coprime homogeneous integral forms of the same degree $d$, at primitive rational parameters $(s:t)$ of height $H_0=\max(|s|,|t|)$. The gcd of the two values is bounded by the resultant. Thus $|Q(s,t)|=O(1)$, since $Z=U$ is integral. By compactness the larger of the two values in modulus is $\asymp H_0^d$, so $u=d\log H_0+O(1)$.

Let $R$ be the primitive squarefree part of $PQ$, of degree $r$. Its value outside $S$ has logarithm $o(\log H_0)$, by (10). Factor $R$ into distinct linear forms over $\overline{\mathbf Q}$. At a finite prime in $S$ at most one factor can be small, up to fixed constants, by primitivity and nonzero pairwise determinants. At infinity at most one can be small relative to $H_0$. At each place use a smallest factor and a fixed independent companion. The product over the places is at most
$$
           O\big(H_0^{2-r}|R(s,t)|/[R(s,t)]_S\big)
                  = H_0^{2-r+o(1)}\ \text{up to a bounded factor}.
$$
There are only finitely many choices of forms. If $r>2$, the Subspace Theorem puts the parameters on finitely many lines, impossible.

There is therefore one zero and one pole, each rational. Changing parameter gives $U=C z^d$, with $C>0$ fixed rational and $z$ rational. By scaling the parameter we may take $C$ a positive $d$-th-power-free integer for $d>1$, and $C=1$ for $d=1$. Then $z$ is integral, $C$ is odd, and $|z|$ satisfies the support hypothesis in (11). We may take $z>0$ by a fixed sign choice. The phase $\xi$ is a rational function of $z$ over $K=\mathbf Q(i)$.

The polynomial $Cz^d+i$ is irreducible over $K$. To see this take a root $\gamma$ of the reciprocal, so $\gamma^d=iC$. Put $g=\gcd(d,(v_p(C))_{p\mid C})$, with $g=d$ if $C=1$. By (10), $g$ is a power of two. Write $C=C_0^g,\ d=g d'$. Then $\zeta=\gamma^{d'}/C_0$ satisfies $\zeta^g=i$, of degree $g$ over $K$ by Eisenstein at $1+i$ after shifting the variable by 1. The extension is unramified at odd primes since the polynomial discriminant is a unit there. At each prime above $p\mid C_0$, every root of $X^{d'}-\zeta C_0$ has valuation $v_p(C_0)/d'$, normalized by $v(p)=1$. Taking the constant term of a monic factor of degree $l$ gives $d'\mid l v_p(C_0)$ for each $p$. Hence $d'\mid l$, since the common gcd with $d'$ is one. This proves irreducibility, including $d'=1$.

In the rational function for $\xi$, the two factors $Cz^d\pm i$ have opposite orders, say $j,-j$, since $\xi\bar\xi=1$ identically. Removing them leaves $\xi((U-i)/(U+i))^j=R_0(z)$, where the numerator and denominator of $R_0$ are coprime to $1+C^2z^{2d}$ and nonzero at zero. The latter follows from $R_0\bar R_0=1$. By Bézout, prime factors of their values over $F$ lie above fixed primes and cost $o(u)$ by (11). Primes outside $F$ cost $o(u)$ in the reduced fraction by the norm bound on $\rho$. Hence $\log H(R_0(z))=o(u)$. A nonconstant function would give $(\deg R_0)\log z+O(1)$ by leading terms and the bounded gcd. A constant contradicts (8).

For a divisor of $U+i$ with $A,B\to\infty$, (8) holds. The heights for $j=0,1$ grow like $\sqrt A,\sqrt B$ up to bounded factors by primitivity, and other shifts have at least as large odd-prime contributions. Use the signed fractions of §4, changing the absent 2-component to $v_2(A)$ at cost $O(1)$ after multiplying the difference by $u$. In §2 use the basis triangular by lowest $Z$-degree at every prime with $\limsup v_q(U)/u>0$. The sum of the $Z$-contributions now cancels $Mu/2$ up to $o_D(u)$ by (10), and (11) gives the negligible valuations of resultants and of $F$ required in §§2 and 4.

For the full local weights in (4), at every $q\in S_+$ the binary form $\Xi(\mathcal A(0),\mathcal B(0))$ has distinct linear factors, as proved in §3. Choose coordinates over a fixed number field so no factor is at infinity. For any fixed $k$ the linear factors lift modulo $Z^k$ to polynomial linear forms. Indeed each simple root can be extended one coefficient at a time by dividing the next error by its nonzero derivative at zero. Returning to the original coordinates gives a factorization modulo $Z^k$ up to a polynomial scalar with nonzero constant term. At $Z=U$ the error has valuation at least $k v_q(U)-O_k(1)$. Take $k$ large enough for this to exceed $v_q(\Xi(x,y))=O(u)$. Since $q\nmid Ag$ eventually, the lifted linear forms contribute at least the full valuation of $\Xi(x,y)$ times $\log q$, up to $O_k(1)$. At the other primes the quadratic forms used in §3 still work, since the specializations at zero are pairwise coprime. This proves the claimed extension.

The perfect-power condition matters. Take $U=W^3,\ W=3^n$ and $\alpha=W-i$, which divides $U+i$. The complementary norms $W^2+1,W^4-W^2+1$ are coprime since their gcd divides 3. Thus $V\to4/9$ and (8) holds. In (9), taking $\rho$ to account for a unit and the factor above 2, the targets 1 at infinity and $-1$ at 3 give a sum $(2/3+o(1))u$.

## 6. Verification

[GaussianAllocation.lean](../lean/GaussianAllocation.lean) checks the mean-difference identities with one and two signs, the inequalities in (6) including the signed imbalance term, the passage from $T'$ to $T$, the single-prime case and the three limiting constants. The arguments using the Subspace Theorem, Siegel's theorem, and Gaussian factorization are written proofs.

[Exact arithmetic controls](../scripts/gaussian_allocation.py) check 2,736 splittings and 3,004 choices of representation obtained from them, including 268 nonprimitive ones. They also include 969 signed assignments, 343 using both signs, with 13,816 local Taylor divisibilities and 3,876 rational divisibilities. The controls use rational weights in the finite inequalities, small odd integers $U$ and six terms of the actual sequence. They do not measure ineffective errors or establish finiteness of any exceptional set.
