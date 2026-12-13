# A four-seventeenths bound for the 29-part of either neighbor

Let $b\ge227$, $x=29^b$, and let $p$ be any integer satisfying
$p^2\mid 169x^2+1$ and $p^4\ge x^3$. For either $\sigma\in\{1,-1\}$, every power $t=29^k$ dividing $p-\sigma$ satisfies

$$
 t^{17}<170^{17}x^4,\qquad 17k\le 4b+25.
$$

In particular both $v_{29}(p-1)$ and $v_{29}(p+1)$ are at most $\lfloor(4b+25)/17\rfloor$ for an exceptional prime $p$. On the progression $b=227+256j$, the earlier theorem gives $4k\le b+1$. At $b=227$ the upper bound drops from $57$ to $54$. [Note 00](00-effective-abc.md) proves finiteness of the benchmark indices admitting an exceptional prime. [Previous bound, Note 41](41-moving-prime-ring-class.md) · [`MovingPrimeQuarter.moving_prime_quarter_cutoff`](../lean/MovingQuarterBound.lean)

## Proof of the power bound

Neon derived the auxiliary polynomials and the effective constant in the December 9, 2026 multi-order Padé proof. Set $z=\sigma p$, $Z=|z|$, $m=(169x^2+1)/z^2$, and $u=mz^2-1=169x^2$. Then $t\mid z-1$. Reduction modulo $4$ gives $z$ odd and $m\equiv2\pmod4$. The positive cofactor therefore satisfies $m\ge2$. Reduction modulo $29$ gives $29\nmid z$, which permits cancellation of powers of $z$ in the following identities. [Auxiliary polynomials and identities](../lean/BenchmarkFourSeventeenths.lean)

* **Lower range, $Z^{17}<x^{13}$.** The polynomial $P_1$ has nineteen monomials $z^im^j$ with $3i+2j\le12$. Its identity has the form
  $$
  z^{12}P_1=(z-1)^{13}Q_{10}+u(z-1)^5Q_{11}+u^2R_1.
  $$
  Hence $29^{\min(13k,2b+5k,4b)}\mid P_1$. Parity makes $P_1$ odd. Using $x^3\le Z^4$ and $mZ^2\le170x^2$ to bound its monomials gives $|P_1|^{17}\le C_1^{17}x^{52}$, with $C_1=179546685346913313$. If the minimum is $13k$, use $C_1<170^{13}$. If it is $2b+5k$, cancellation gives $t^{85}\le C_1^{17}x^{18}$, and $C_1^{17}<170^{85}x^2$. The remaining minimum $4b$ would force $x^{16}\le C_1^{17}$, which fails already at $x=29^{227}$.
* **Middle range, $Z^{17}\ge x^{13}$ and $Z^9<x^8$.** The nine-term polynomial $P_2$ satisfies
  $$
  z^8P_2=(z-1)^8(21z^2+8z+1)+uR_2.
  $$
  Thus $29^{\min(8k,2b)}\mid P_2$, and $P_2\equiv2\pmod4$. The size estimate is $|P_2|^{17}\le C_2^{17}x^{32}$ with $C_2=934737206$. The inequality $C_2^{17}<x^2$ rules out the minimum $2b$. The bound for $t^8$ now gives the result since $C_2<170^8$.
* **Upper range, $Z^9\ge x^8$.** The row gives $m^9\le170^9x^2$ and $29^{\min(k,2b)}\mid m-1$. If $k\ge 2b$, then $m>x^2$ would give $x^{16}<170^9$. Thus $t<m\le170x^{2/9}$, which implies the claimed power bound.

The integer inequality follows from $170^{17}<29^{26}$. Indeed $29^{17k}<29^{4b+26}$ forces $17k\le4b+25$.

## Cofactor and formal scope

Suppose $DY^2=169x^2+1$ with $Y^4\ge x^3$. Applying the signed bound to $Y$ handles both neighbors of the square factor. For $29^k\mid D-1$, put $e=\min(k,2b)$. The row gives $29^e\mid Y^2-1$. Since $29$ cannot divide both $Y-1$ and $Y+1$, one neighbor is divisible by $29^e$. Therefore $17e\le4b+25$. As $34b>4b+25$, this forces $e=k$ and gives the same bound on the depth of $D-1$.

Lean proves the two polynomial identities, their nonvanishing in the stated parity classes, the size estimates, and the effective row inequality in `effective_cutoff`. The declarations `signed_square_power_cutoff`, `signed_square_depth_cutoff`, and `cofactor_depth_cutoff` prove the applications above, including the integer bounds for every $b\ge227$. All four declarations are in the namespace `BenchmarkFourSeventeenths`. [Lean proofs](../lean/BenchmarkFourSeventeenths.lean)
