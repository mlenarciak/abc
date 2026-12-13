# Distances to rational squares at the Pell boundary

Let $U>1$ grow through integers whose prime divisors lie in a fixed finite set $S$. Suppose
$$
          U^2+1=mp^2,\qquad
          \varepsilon=U+p\sqrt m,
$$
where $p,m$ are positive integers and $\varepsilon$ generates the units of the maximal order of $\mathbf Q(\sqrt m)$ modulo sign. The letter $p$ need not denote a prime and $m$ need not be squarefree. Write $T=\sqrt m$.

**Theorem.** Fix an integer $n\ge2$ and a positive integer $q$. If
$$
   \frac{\log T}{\log U}\longrightarrow\frac1n,\qquad
                      p^n\ge c_0 U^{n-1}\quad(c_0>0\ \text{fixed}),
$$
then uniformly for all integers $t$,
$$
 \boxed{\quad |q^2m-t^2|\ \ge\ U^{\,\rho_n-o(1)},\qquad
   \rho_n=\frac{2n^2-n+1}{n^3(n+1)} .\quad}                       \tag{1}
$$
This means a lower bound with exponent $\rho_n-\eta$ eventually for each fixed $\eta>0$. It is ineffective. The denominator $q$ is fixed throughout (1).

In the benchmark $x=29^{227+256j}$, $U=13x$, $p^4\ge x^3$, the unit hypothesis follows from [Note 12](12-supported-pell-units.md). At $p=x^{3/4+o(1)}$ the theorem gives
$$
 |q^2m-t^2|\ \ge\ x^{29/320-o(1)},\qquad
      \|q\sqrt m\|_{\mathbf R/\mathbf Z}\ \ge\ x^{-51/320-o(1)} .
$$
For the second assertion take the nearest integer to $q\sqrt m$ and divide the first bound by $q\sqrt m+t$. In particular both adjacent squares are covered. [Note 87](87-primitive-norm-gap.md) gives $1/16$ in the first estimate when $q=1$. The argument below exploits the prime support of $U$. It leaves open the existence of infinitely many large prime square hits.

## 1. The two coefficients and a bound between the boundary values

We may replace $t$ by $|t|$. Write
$$
 k=n+1,\quad H=t+qT,\quad h=qT-t,\quad d=q^2m-t^2=Hh,\quad
       A+aT=\varepsilon(t-qT)^k .
$$
Here $A,a$ are integers and $d\ne0$. Indeed $U^2+1$ is strictly between consecutive squares. Set $E=qA+at$, $D=qA-at$. By conjugation and multiplication,
$$
 \begin{split}
 A-aT&=-H^k/\varepsilon,\qquad
       2aT=H^k/\varepsilon+\varepsilon(-h)^k,\\
 E&=q\varepsilon(-h)^k-ah,\qquad
       aH-E=qH^k/\varepsilon,\\
 C:=E/d&=-[T]\big(\varepsilon(t-qT)^{k-1}\big)\in\mathbf Z,
       \qquad CD=a^2+q^2(-d)^n .                                  \tag{2}
 \end{split}
$$
The notation $[T]$ extracts the coefficient of $\sqrt m$. The last identity uses $A^2-ma^2=-(-d)^k$.

Both $a$ and $C$ are nonzero. If $\varepsilon(t-qT)^j$ were rational for $j\ge2$, then $w=(t-qT)/(t+qT)$ would satisfy $w^j=-\varepsilon^{-2}$. Both $w$ and its inverse are algebraic integers by their powers. The norm of $w$ is one, so $w=\pm\varepsilon^{2i}$ for an integer $i$. Taking absolute values gives $ij=-1$, impossible. Use $j=k,k-1$.

Here is a complementary elementary estimate. Suppose
$$
 \frac{\log T}{\log U}\to s,\qquad \frac1{n+1}<s<\frac1n .
$$
Even with $q=U^{o(1)}$ a varying positive integer, and with arbitrary prime support of $U$,
$$
              |d|\ge U^{((n+2)s-1)/(n+1)-o(1)}.                  \tag{3}
$$
Otherwise, along a sequence violating this with fixed slack, $t\sim qT$, $H=U^{s+o(1)}$, and
$$
 2|a|\le H^{n+1}/(T\varepsilon)
              +\varepsilon |d|^{n+1}/(T H^{n+1})=o(1).
$$
The first exponent is $ns-1<0$ and the second is strictly negative by the assumed slack. This contradicts integrality. The same proof at $s=1/n$ for fixed $q$ works with exponent $2/(n(n+1))$ if $p^n/U^{n-1}\to\infty$, since the first term then tends to zero.

For (1) assume instead a sequence with $|d|\le U^{\rho_n-\eta}$. Here
$$
 \rho_n<\frac2{n(n+1)},\qquad
 H\sim 2qT,\qquad \varepsilon |h|^k= o(H^k/\varepsilon),\qquad
 a\sim \frac{H^k}{2T\varepsilon}\sim
                2^{n-1} q^{n+1}\frac{U^{n-1}}{p^n}.
$$
The hypothesis on $p^n$ makes $a$ bounded. Pass to a fixed positive integer $a$. Also $E=o(T)$, $D=E-2at\sim -2aqT$ and $T^n/U$ has a positive limit. In particular $C,D$ have size at most a fixed power of $U$.

## 2. A polynomial trace on a surface

In this section $a,q$ are fixed. Use the surface with coordinates $(d,C,D)$ and equation
$$
               CD=a^2+q^2(-d)^n .                                  \tag{4}
$$
Define $b_0=L_0=1$, $b_1=C$, and for $1\le j\le n$ put
$$
   b_{j+1}=C b_j+q^2(-d)^{n-j}L_{j-1},\qquad
   L_j=D L_{j-1}+(-d)^j b_j .
$$
Then the trace and Pell denominator on our rows are given by
$$
 \begin{split}
 P(d,C,D)&=(-1)^k\big(2a^2 b_n+(dC-D)b_{n+1}\big)=2q a^k U,\\
 p&=(-1)^k b_{n+1}/a^n .                                          \tag{5}
 \end{split}
$$
Indeed put $v=a(t+qT)$. It satisfies $v^2=(dC-D)v+a^2d$ and $q(A+aT)=D+v$. By induction
$$
 (D+v)v^j=d^j(a^2 b_{j-1}+b_j v),\qquad 1\le j\le n+1.
$$
For $j=1$ this follows from the quadratic. The induction needs $d b_{j+1}=(dC-D)b_j+a^2 b_{j-1}$. Equivalently $D b_j-a^2 b_{j-1}=q^2(-d)^{n-j+1}L_{j-1}$, true first by (4) and then by the two recurrences. At $j=n+1$ the left side is $q a^k\varepsilon(-d)^k$. Comparing the two coefficients gives (5).

Give $d,C,D$ weights $2,n-1,n+1$ respectively. The recurrences show that $b_j,L_j$ have weighted degree at most $j(n-1),j(n+1)$, so $P$ has weight at most $n(n+1)$. Its coefficient on $D^n$ is $(-1)^n q^2$. In fact at $d=C=0$, $b_{n+1}=q^2D^{n-1}$. Write $P_0$ for the part of weight $n(n+1)$. Thus
$$
                  P_0(0,0,D)=(-1)^n q^2D^n .                       \tag{6}
$$

Pass to an infinite subsequence with $U=u_0 u^n$ for a fixed positive integer $u_0$ and integers $u$ supported on $S$, by taking valuation residues modulo $n$. Adjoin the equation
$$
                       P=2q a^k u_0 u^n.                           \tag{7}
$$
We record two independence facts for this surface.

**Irreducibility on $C\ne0$.** Eliminate $D$ by (4). Regarding $d,C$ as indeterminates, $P$ now has leading term $(-1)^k d C^{n+2}$ as $C\to\infty$. Indeed $D=O(C^{-1})$, $b_j$ has leading term $C^j$ and $L_j=O(C^j)$, using both recurrences. Since $d$ is an indeterminate this leading coefficient is no $\ell$th power in $\overline{\mathbf Q}(d)$ for any prime $\ell\mid n$. Thus $P/(2q a^k u_0)$ is no such power in $\overline{\mathbf Q}(d,C)$. Equation (7) is irreducible in $u$ over this field. To see the binomial criterion directly, the field contains all $n$th roots of unity, so on adjoining one root the Galois group acts by a subgroup of them. A proper subgroup of order $r<n$ would put the $r$th power of the root in the base field, contrary to the power test.

**Independent coordinates.** In $\overline{\mathbf Q}(C)[d,u]$ the defining polynomial is therefore irreducible by Gauss’s lemma. Its degree in $d$ is $n^2$, from $D^n$ alone. Indeed for any other monomial $d^i C^s D^j$ the weight bound gives $2i+(n+1)j\le n(n+1)$ and $j<n$, hence $i+nj<n^2$. It follows that $d$ has degree $n^2$ over $\overline{\mathbf Q}(u,C)$. The $n^2$ monomials $d^i D^j$ with $0\le i,j<n$ are independent there by their distinct degrees $i+nj$ after eliminating $D$. Also $u,C$ are algebraically independent, by the positive $d$-degree. For every $M\ge1$ this gives
$$
     Y=d^i D^j C^\ell,\quad 0\le i,j<n,\quad 0\le\ell<M,\qquad
     N=n^2 M                                                       \tag{8}
$$
as an independent family over $\overline{\mathbf Q}(u)$.

No fixed nonzero linear combination over $\overline{\mathbf Q}$ of $u^lY$ on a finite range of nonnegative $l$ can vanish infinitely often. Such a relation would cut out a curve or a finite subset of this irreducible surface. The functions $p$ in (5) and $m=(t^2+d)/q^2$ with $t=(dC-D)/(2a)$ would then obey a fixed polynomial relation. The [fixed-curve theorem of Note 59](59-curves-of-pell-digits.md#a-finite-set-of-trace-primes) bounds $p$ on such rows, whereas $p=U^{1-1/n+o(1)}$. This is where the proof uses the integral Pell denominator and Siegel’s theorem.

## 3. Cancellation at the large real root

Set
$$
   \tau=u^{-1/(n+1)},\qquad z=\tau^2 d,\qquad
   c=\tau^{n-1} C,\qquad v=\tau^{n+1}D .
$$
Our assumed failure of (1) gives $|z|\le u^{-\gamma}$ eventually for some
$$
       \gamma>\frac{n-1}{n^2(n+1)},\qquad
       \frac2{n+1}-n\rho_n=\frac{n-1}{n^2(n+1)}.                  \tag{9}
$$
After substitution the equations become
$$
 cv=a^2\tau^{2n}+q^2(-z)^n,\qquad
 \tau^{n(n+1)}P(\tau^{-2}z,\tau^{1-n}c,\tau^{-n-1}v)
                      =2q a^k u_0 .                              \tag{10}
$$
The second left side is a polynomial by the weight bound. We have $v\to v_0<0$ by §1, and $c\to0$ by the first equation. At $z=\tau=0$, (6) gives $(-1)^n q^2 v_0^n=2q a^k u_0$. The Jacobian of (10) in $(c,v)$ is invertible there, with diagonal $v_0, n(-1)^n q^2 v_0^{n-1}$ and upper right entry zero. The analytic implicit function theorem supplies convergent power series $c(z,\tau),v(z,\tau)$ representing our rows near the limit. Their coefficients are algebraic by recursion using this Jacobian.

Write $w_i$ for the weights of the monomials $Y_i$ in (8) and $F_i(z,\tau)$ for their normalized values $\tau^{w_i}Y_i$. For every $(n+1)$st root of unity $\xi$,
$$
          F_i(\xi^2 z,\xi\tau)=\xi^{w_i} F_i(z,\tau).                \tag{11}
$$
Indeed $(\xi^{n-1} c,v)$ gives a solution at $(\xi^2 z,\xi\tau)$ with the same initial value, so uniqueness applies.

We explain why these analytic expressions give **fixed linear forms**. Reorder the $N$ series and use triangular row operations over convergent power series in $\tau$ to make row $i$ divisible by $z^i$, numbering from $0$. At stage $j$ the remaining rows are divisible by $z^j$. Among their coefficients of $z^j$ choose as pivot a nonzero series of least order in $\tau$. The ratios needed to eliminate the coefficient in the other rows are analytic, with algebraic coefficients. When all such coefficients vanish, simply retain any row as row $j$. Continue to the end. In the ordering so obtained the new series have the form
$$
              F_i+\sum_{s<i} B_{is}(\tau) F_s=O(|z|^i).
$$
The estimate is uniform on a smaller polydisk. The operations respect (11). The coefficient of $z^j$ in row $i$ transforms by $\xi^{w_i-2j}$, so any ratio for elimination transforms by $\xi^{w_i-w_s}$. This also holds for the resulting $B_{is}$ by composition. Consequently
$$
            [\tau^r]B_{is}\ne0\quad\Longrightarrow\quad
                      r\equiv w_i-w_s\pmod{n+1}.                   \tag{12}
$$

Truncate the $B_{is}$ through some fixed degree $R$ with $(R+1)/(n+1)>\gamma N$. After undoing the scaling by $\tau^{w_i}$, a coefficient of degree $r$ multiplies $Y_s$ by a fixed algebraic number times $u^{(w_i-w_s-r)/(n+1)}$. **All shifts of $u$ are integers** by (12). The series $F_s$ are bounded, so the discarded tails are $O(u^{-\gamma N})$ before undoing the scaling. Thus there are fixed Laurent polynomials $B^*_{is}$ over $\overline{\mathbf Q}$ with
$$
       \left|Y_i+\sum_{s<i}B^*_{is}(u) Y_s\right|
                       \ll u^{w_i/(n+1)-\gamma i} .                  \tag{13}
$$

## 4. The exponent and the finite places

In (8) the sum of the weights is exactly
$$
              \sum_i w_i = \frac{N(n-1)(M+n+2)}2 .
$$
It follows from (9) that one can fix $M$ so large that
$$
                  \frac1{n+1}\sum_i w_i<\gamma\,\frac{N(N-1)}2 .     \tag{14}
$$
Indeed the threshold on $\gamma$ is $(n-1)(M+n+2)/((n+1)(n^2M-1))$, tending to the right side in (9).

Let $J$ bound the absolute values of all exponent shifts in (13). Use the integral coordinates $u^lY_i$ for $0\le l\le L$ with fixed $L>2J$. At infinity take, for $J\le l\le L-J$, the linear forms in (13) multiplied by $u^l$. This means replacing each term $u^bY_s$ by the coordinate at $(s,l+b)$ with its constant coefficient. Keep unmodified coordinates on the remaining layers. The matrix is triangular with diagonal one in the row order just constructed. For all finite primes in $S$ take the coordinate forms.

The finite factors contributed by $u^l$ cancel their real factors exactly, and the other finite factors are bounded by one. At infinity the unmodified forms are bounded by $O(u^{l+w_i/(n+1)})$ using boundedness of the normalized variables. Thus the product of all absolute values has logarithm at most
$$
 \left(\frac{L+1}{n+1}\sum_i w_i
      -(L-2J+1)\gamma\,\frac{N(N-1)}2\right)\log u+O_{M,L}(1).
$$
Take $L$ large enough **after** $M,J$ are fixed. By (14) the coefficient of $\log u$ is then strictly negative. The coordinates include 1 and have maximum absolute value bounded by a fixed power of $u$. [Schlickewei’s Subspace Theorem, Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5) gives a fixed nonzero linear relation on infinitely many of the rows. Section 2 excluded every such relation. This proves (1).

At $n=4$ the two-dimensional approximation with $E$ in (2) gives a useful comparison. If $|d|\le U^{3/40-\eta}$, then $|E|\ll U^{1/8-5\eta+o(1)}+o(1)$ and $|E|\ge |d|$. The exact identity
$$
   (2a^5 U/q)^{1/4}=aH(1-E/(aH))^{-1/4}(1-\varepsilon^{-2})^{1/4}
$$
places the left side within a negative power of $U$ of $2at+E/4$. The extra cancellation in (13) uses the entire family (8) in place of that single approximation.

## 5. Verification

The [recurrence certificate](../lean/PellBoundaryRecurrence.lean) checks the surface identity with the factor $d$ retained, the coupled recurrences, the integral power identity and trace extraction by summing the conjugate equations. The [weight certificate](../lean/PellBoundaryWeights.lean) checks the degree separation, count by total weight, strict inequalities for the two finite widths, and the exponent $29/320$. The analytic reduction, the field argument and the Subspace Theorem are used in the written proof.

[Integer and local controls](../scripts/pell_boundary.py) include 1,472 applications of the signed recurrences through $n=9$ and 964 constructed controls, including both signs of $d$. They also solve (10) in $\mathbf F_{1009}[z,\tau]/(z^{2n^2+1},\tau^{4n+3})$ at $a=u_0=1$, $q=2$, $v_0=-1$. With $M=2$ the successive eliminations use 22, 97, 261 and 551 nonzero shifts of series terms at $n=2,3,4,5$ respectively, all satisfying (12). These computations check finite truncations. The characteristic-zero argument does not depend on them.
