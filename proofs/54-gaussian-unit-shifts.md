# An effective one-ninth bound for Gaussian unit shifts

Let $j\ge0$, $b=227+256j$, and $x=29^b$. Suppose $\nu,\pi\in\mathbf Z[i]$ satisfy
$$
\nu\pi^2=1-13ix,\qquad N(\nu)\text{ even},\qquad N(\pi)\text{ odd},\qquad N(\pi)^4\ge x^3.
$$
For each Gaussian unit $\eta\in\{1,-1,i,-i\}$ let $k$ be the largest integer such that $29^k\mid\pi-\eta$ in $\mathbf Z[i]$. Then
$$
                         9k\le b+7.
$$
For example, $k\le26$ at $b=227$. The same $\eta$ must work in both completions above 29. The theorem concerns their simultaneous approximation.

On a benchmark row, $p^2\mid1+169x^2$ and $p^4\ge x^3$. Such a $p$ is odd, and $-1$ is a square modulo $p$, so $p$ splits in $\mathbf Z[i]$. Since $13x+i$ and $13x-i$ differ by $2i$, at most one Gaussian prime above $p$ divides $13x+i$. Its norm shows that this factor occurs at least twice. Choose it as $\pi$, write $13x+i=\alpha\pi^2$, and take $\nu=-i\alpha$. Then $N(\pi)=p$ and $N(\nu)=(1+169x^2)/p^2$ is even.

## Proof

Write $z=\pi/\eta$, $m=\nu\eta^2$, $E=mz^2-1=-13ix$, $H=\sqrt{x}$, and $t=\log_H|z|$. Here $|z|=\sqrt{N(z)}$ is ordinary complex modulus. The hypotheses give $t\ge3/4$ and $|m|\le14 H^2/|z|^2$. The size bound gives $z\ne1$. We can assume $k\ge1$.

The distinct prime factors $5+2i$ and $5-2i$ of 29 each give $E$ valuation $b$. At both primes $z$ and $m$ reduce to 1. When a nonzero Gaussian integer has valuation at least $L$ at both, it is divisible by $29^L$, so its ordinary modulus is at least $29^L$. This turns the following polynomial divisibilities into size bounds.

**First interval, $3/4\le t\le7/9$.** Use the 24-term polynomial $P_{72}(z,m)$ defined as `P72` in the accompanying certificate. Its identity there, `P72_taylor_identity`, is over every commutative ring:
$$
 z^{14}P_{72}=(z-1)^{16}Q_0(z)+E(z-1)^7 Q_1(z)+E^2 R(z,m)
$$
with integral polynomial coefficients. Reduction modulo $1+i$ sends $z$ to 1 and $m$ to 0 by the norm parities; $P_{72}(1,0)$ is odd. Thus $P_{72}\ne0$. At the two primes above 29 the identity gives
$$
 29^{\min(16k,b+7k,2b)}\le |P_{72}|.
$$
For each monomial $c z^a m^h$, set $d=\max_{t\in\{3/4,7/9\}}(at+h(2-2t))$. Its weight is affine in $t$, and $d\le32/9$ for every monomial. After division by $H^{32/9}$ its modulus is bounded by
$$
 |c|14^h\,29^{-\lfloor(227/2)(32/9-d)\rfloor}.
$$
Summing gives at most $118641584$, whose ninth power is strictly smaller than $29^{56}$. Therefore $9\min(16k,b+7k,2b)<16b+56$. Since $b\ge227$, either of the first two alternatives gives $9k<b+8$ and the third is impossible. The polynomial definitions and exact endpoint calculations are in the [Lean certificate](../lean/GaussianNinthCertificate.lean).

**Second interval, $7/9\le t\le8/9$.** Take
$$
 P=21z^2+(-672m^2-960m-160)z+m^4-15m^3+210m^2+1050m+525.
$$
The identity `jet` gives $z^8P=(z-1)^8(21z^2+8z+1)+ER(z,m)$. The quadratic at 1 equals 30 and $R(1,1)=-875$, both units modulo 29. At either split prime the two summands have valuations $8v(z-1)$ and $b$. The progression gives $b\equiv3\pmod8$, so these valuations differ and $P\ne0$. Consequently $29^{\min(8k,b)}\le|P|$. All nine monomial weights are at most $16/9$, and their absolute coefficients weighted by $14^h$ sum to $281294<29^4$. Thus $9\min(8k,b)<8b+36$. This forces $9k<b+9/2$.

**Third interval, $t\ge8/9$.** The even norm of $m$ gives $m\ne1$. Since $E=(m-1)+m(z^2-1)$, we have
$$
 29^{\min(k,b)}\le |m-1|\le 15 H^{2/9}=15x^{1/9}.
$$
The inequality $15^9<29^8$ gives $9k<b+8$. Integrality finishes all three intervals.

## Verification and square-divisor control

The Lean module checks the two polynomial identities, residues, the progression argument under its specified local orders, the monomial coefficient bounds, and the final integer implications. The split-prime divisibility and complex-modulus estimates are proved above. A standard-library Python check independently expands the needed Taylor coefficients using binomial coefficients and evaluates the size bounds with rational arithmetic. Run `python3 scripts/gaussian_unit_shifts.py` from the repository root. [Lean module](../lean/GaussianNinthCertificate.lean) · [Python check](../scripts/gaussian_unit_shifts.py)

For a square divisor on the progression, take $\pi=-86+29i$, $N(\pi)=8237$ prime, $j=12645391$ and $b=3237220323$. Reducing $(13\cdot29^b+i)\overline{\pi}^2$ modulo $8237^2$ gives zero in both coordinates, so $\pi^2\mid13\cdot29^b+i$. Here $k=1$ for $\eta=1$. The prime is below the exceptional size threshold.
