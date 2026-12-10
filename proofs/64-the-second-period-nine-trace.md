# The second prescribed trace of the period-nine family

Let $A,R$ be integers, $F=1+AR$, and $H$ the product of the digit matrices $\left(\begin{smallmatrix}z&1\\1&0\end{smallmatrix}\right)$ for $z=A,AF^3,AF,AF^2$, in that order. Write $P=(HH^{\mathsf T})_{11}$ and $D=(HH^{\mathsf T})_{12}$. The trace is $T(A,R)=(AF^4+R)P+2D$. The target at index 483 is $T_*=26\cdot29^{483}$. The positive continued-fraction family uses positive even $A,R$. The test also covers signed coordinates, with arbitrary prime factors of the cofactor. [Definition and first-trace exclusion](63-the-period-nine-trace.md)

**The only integer solution is $(A,R)=(0,T_*)$.** In particular the positive period-nine family misses the trace at 483. Together with the exclusion at 227, its next open positive index is 739. The unrestricted question whether $1+169\cdot29^{966}$ has a prime-square divisor $p^2$ with $p^4\ge29^{1449}$ remains open.

The certificate covers all 128 even residues of $A$ modulo 256 with 128 auxiliary polynomials of total degrees 23 through 25. It checks 29,835 exact 2-adic samples. The finite-field witness primes are 3, 5, 7. The Lean file proves the sampling theorem for this trace and the signed height bounds. The integer verifier replays the coefficient data and the finite sieves. [Certificate verifier](../scripts/benchmark_trace_483.py) · [Lean transfer](../lean/PellTraceInterpolation.lean)

## A polynomial that vanishes on a whole residue class

Put $h=A^2F^4$. Direct multiplication gives $T(A,R)=R+A\,G(A,F)$, where

$$
G(A,F)=h^4+(5F+4)h^3+(10F^2+11F+6)h^2+(10F^3+9F^2+7F+4)h+5F^4+F^3+F^2+F+1.
$$

Work modulo $M=2^B$. For even $a$, the map $r\mapsto T_*-aG(a,1+ar)$ takes inputs congruent modulo $2^j$ to outputs congruent modulo $2^{j+1}$. Its $B$-fold iterate starting at zero agrees modulo $M$ with every fixed point and with the next iterate. Performing the same iterations with an indeterminate $X$ produces an integer polynomial $L_B(X)$. At every even $a$, $L_B(a)$ is the unique solution of $T(a,r)=T_*\pmod M$. The verifier computes each root by Newton doubling and checks it against the four digit matrices. The derivative in $r$ is odd. [Kernel-checked trace identity and implicit polynomial](../lean/PellTraceInterpolation.lean) · [Independent integer verifier](../scripts/benchmark_trace_483.py)

For an even representative $a_0\bmod256$ and an auxiliary polynomial $C(A,R)\in\mathbf Z[A,R]$, put $k=\lceil B/8\rceil$. Modulo $M$, the polynomial

$$
C\big(a_0+256z,L_B(a_0+256z)\big)
$$

has degree less than $k$ as a function of $z$. Its coefficient of $z^j$ is divisible by $256^j$. If its first $k$ values at $z=0,\ldots,k-1$ vanish, the forward-difference formula gives vanishing at every nonnegative integer $z$. The coefficient of the last value in a forward difference is one, so this implication also works over $\mathbf Z/2^B\mathbf Z$. For signed $A\equiv a_0\pmod{256}$, choose a nonnegative representative of $(A-a_0)/256$ modulo $M$. Consequently $M\mid C(A,R)$ on every integral row in the class. [Lean theorems `samples`, `nilpotent_samples` and `trace_disk`](../lean/PellTraceInterpolation.lean)

## The absolute bound and the second prime

The only trace-compatible pairs modulo 4 are $(0,2)$ and $(2,0)$, so both coordinates are even. At $R=0$ there is no solution modulo 7. At $A=0$ the trace is exactly $R$, giving the boundary point $(0,T_*)$. For each of the two coordinates and each sign, a projection sieve excludes all nonzero even magnitudes through $L=135{,}270{,}438$. For each odd prime through 313 the verifier makes the complete table of trace-compatible pairs. It tests a candidate value by asking whether its residue occurs in the relevant projection at every prime. This check is specific to 483 and runs within the standalone verifier. [Signed coordinate sieve](../scripts/benchmark_trace_483.py) · [Lean parity and axis checks](../lean/PellTraceInterpolation.lean)

Write $u=|A|$, $v=|R|$. For $u,v\ge2$ there is an exact opposite-sign height window

$$
u^{25}v^{16}-16u^{24}v^{15}<T(u,-v)<u^{25}v^{16}. \tag{1}
$$

Subtract the lower bound from the trace, and the trace from the upper bound. After $u=2+x$, $v=2+y$, the differences have respectively 360 and 400 nonzero coefficients, with minima 120 and 16. Lean checks the inequalities by polynomial expansion and positivity. The coefficient 16 is sharp even along the diagonal. There $T(u,-u)=u^{41}-16u^{39}+120u^{37}+O(u^{36})$. [Independent coefficient checks](../scripts/benchmark_digit_curves.gp)

On the positive branch $T(u,v)>u^{25}v^{16}$, and $T(-a,-r)=-T(a,r)$. Thus for $u,v>L$ the trace has the sign of $A$ and

$$
u^{25}v^{16}< H_*=\left\lceil T_* L^2/(L^2-16)\right\rceil,\qquad
u<U=13\cdot10^{22}.
$$

Indeed $uv\ge L^2$, and the verifier checks $H_*<U^{25}L^{16}$. These bounds cover both possible signs of $R$. [Lean height window, sign identity and endpoint certificate](../lean/PellTraceInterpolation.lean)

For $e=16i-25j$, set

$$
W_{ij}=1+\left\lfloor\left(\left\lfloor H_*^j U^{\max(e,0)}/L^{\max(-e,0)}\right\rfloor\right)^{1/16}\right\rfloor .
$$

Indeed $|A^iR^j|^{16}\le H_*^j u^{e}$. At $e\ge0$ use the upper endpoint for $u$, and at $e<0$ use the lower endpoint. For $C=\sum c_{ij}A^iR^j$, the verifier checks $\sum |c_{ij}|W_{ij}<M$ with integer arithmetic. Divisibility then forces $C(A,R)=0$ over the integers. Finally, at the certificate's auxiliary prime $q$, it checks every pair $(a,r)\bmod q$ with $T(a,r)\equiv T_*\pmod q$. At each such pair at least one of the vanishing polynomials takes a nonzero value. This excludes the entire class, with both coordinates free to vary. [Lean monomial bounds and vanishing implication](../lean/PellTraceInterpolation.lean) · [Height, sample and finite-field checks](../scripts/benchmark_trace_483.py)

For example, the certificate at $A\equiv0\pmod{256}$ has one polynomial of total degree 23 with 196 terms. Here $B=1761$, so 221 samples suffice. The absolute bound is less than $2^{1761}/3$. At $q=3$ the three trace-compatible pairs are $(0,1),(1,0),(1,1)$, where the polynomial takes the respective values $1,1,2$.

## Reproduction

Run `python3 scripts/benchmark_trace_483.py` from the repository root with Python 3.11 or later. Each entry in the compressed JSON gives the residue $a_0$, the precision $B$, the auxiliary prime $q$ and the polynomials as integer triples $[i,j,c_{ij}]$. The verifier enforces complete coverage of the even residues modulo 256. The digit-matrix check at each sample is independent of the expanded trace used for Newton iteration. [Integer coefficients](../scripts/data/period_nine_trace_483.json.xz) · [Verifier](../scripts/benchmark_trace_483.py)

The coefficients were found by evaluating monomials at consecutive points of the rational chart on a 2-adic residue class, taking integer combinations divisible by the target modulus, and applying lattice reduction after scaling each monomial by its height bound. The verifier starts directly from the integer coordinate $A$. Its proof and running requirements are independent of the choice of chart, reduction software and lattice basis. [Rational chart](63-the-period-nine-trace.md#a-rational-parameter-at-every-prescribed-trace) · [Lattice reduction software at the revision used](https://github.com/keeganryan/flatter/tree/d2b8026f29b4a69e987b15d4b240f8a5053275d3)
