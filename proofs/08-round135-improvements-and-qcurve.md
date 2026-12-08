# Round 135 Error-Term Improvements and Unramified-at-p Mordell Q-Curve

This note accompanies four standalone Lean 4 modules verified with `lean -DwarningAsError=true` and `leanchecker`:

- [`../lean/RebalancedGlobalCount.lean`](../lean/RebalancedGlobalCount.lean)
- [`../lean/HeightLowerBoundED.lean`](../lean/HeightLowerBoundED.lean)
- [`../lean/BalancedPadicLattice.lean`](../lean/BalancedPadicLattice.lean)
- [`../lean/MordellQCurve.lean`](../lean/MordellQCurve.lean)

---

## 1. Subexponential Saving and Critical-Exponent Convergence in the Global All-Height Count

For coprime odd 3-unit integers $r > s > 0$, set $L_1=r, L_2=s, L_3=(r-s)/2, L_4=(r+s)/2$, $J = \operatorname{rad}(L_1 L_2 L_3 L_4)$, and $D = \operatorname{sf}(r^4 + s^4)$. Let $A$ be the product of the three smallest mark radicals ($A^4 \le J^3$) and $N = a D$ with $a = \min_i \operatorname{sf}(L_i)$ ($N^4 \le J D^4$).

- **`RebalancedGlobalCount.four_triple_primitive_additions`** certifies that each of the four 3-of-4 subsets of $\{L_1, L_2, L_3, L_4\}$ gives a coprime positive addition $u + v = w$ with $\operatorname{rad}(uvw) \le 2 \prod_{j \in S} \operatorname{rad}(L_j)$ that uniquely determines $(r, s)$ as an ordered triple. Choosing the minimizing 3-of-4 subset $S^*$ whose radical product equals $A$ yields a coprime positive addition with $\operatorname{rad}(uvw) \le 2A$, and summing over the four possible choices of omitted index shows that the number of allowed pairs with $A \le Y_1$ is at most $4 N(2 Y_1)$, where $N(R)$ counts ordered primitive positive additions with radical $\le R$ across all heights.
- **`RebalancedGlobalCount.rebalanced_dichotomy`** certifies that for every $0 < \lambda \le 1/2$, $c = 3/(4+2\lambda)$, $\theta = c\lambda$, and any rebalancing factor $E > 0$, every pair with $J D^\lambda \le T$ satisfies
  $$A \le T^c E \qquad\text{or}\qquad N \le T^c E^{-(1-\theta)/\theta}.$$
- Combining `N(R) \ll R \exp(-c_0 \log R / \log\log\log R)` (Round 32) on Branch 1 with the uniform Mordell bound `O(Y_2 (1 + \log Y_2)^B)` on Branch 2 and setting
  $$E = (1 + \log T)^{\theta B} \exp\!\left(\theta c c_0 \frac{\log T}{\log\log\log T}\right)$$
  replaces Round 135's $O(T^{3/(4+2\lambda)}(1+\log T)^B)$ with
  $$\#\{(r, s) : J D^\lambda \le T\} \ll T^{3/(4+2\lambda)} \exp\!\left(-c_1 \frac{\log T}{\log\log\log T}\right)$$
  for every $0 < c_1 < (1-\theta)c c_0$ (at $\lambda = 1/2$, any $0 < c_1 < \frac{21}{50}c_0$). In particular, the critical series $\sum_{r,s} (1+\log(J\sqrt{D}))^K / (J\sqrt{D})^{3/5}$ converges unconditionally for every real $K$.

---

## 2. Eliminating the Uniform-Mordell Log Exponent on Prime-Power Rows

On prime-power rows $H = p^k$ ($P < p \le 2P$, $r/s$ in a compact subinterval $I \subset (1,\infty)$), for every integer $k \ge 1$ (odd or even):

- **`HeightLowerBoundED.height_lower_bound`** proves that for every squarefree $D > 0$ and every non-torsion rational point $R$ on $E_D: Y^2 = X^3 + D^2 X$ with $X/D = m/n > 0$ in lowest terms, $D \mid mn(m^2+n^2)$ and hence $D \le 2 \max(m, n)^4$. Combined with the $D$-independent duplication sandwich $2\hat h(R) = \log H(z) + O(1)$, every non-torsion point satisfies $2\hat h(R) \ge \frac{1}{4}\log D - \frac{19}{12}\log 2$.
- For $P^k < D \le M$, every row point has $r \le C_I P^k < C_I D$, hence $2\hat h(P_{r,s}) \le 2\log D + O_I(1)$. Euclidean ball packing in $E_D(\mathbb{Q})/\text{tors}$ yields ratio $R_{\text{ball}}/r_{\min} \le 2\sqrt{2} + o(1)$, hence at most $(1 + 4\sqrt{2} + o(1))^{\operatorname{rk} E_D(\mathbb{Q})} \le 2^{3\,\operatorname{rk} E_D(\mathbb{Q})}$ ordered pairs per $D$.
- **`HeightLowerBoundED.two_isogeny_to_congruent_number`** certifies the explicit rational 2-isogeny from $E_{2d}$ to the congruent number curve $E'_d: Y^2 = X^3 - d^2 X$, so $\operatorname{rk} E_{2d}(\mathbb{Q}) = \operatorname{rk} E'_d(\mathbb{Q}) \le s(d)$. By Heath-Brown (1994, *Invent. Math.* 118, Theorem 1, $k=3$, $c_3 = 135$), summing over $d \le M/2$, $d \equiv 1 \pmod 8$ gives $O(M)$ bad slopes without any logarithmic loss, while $D \le P^k$ contributes $O_I(P^{k+1}/(\log P)^{7/4})$ by Round 132's per-row count.
- Consequently, for **every** integer $k \ge 1$ (odd and even) and any $w(P) \to \infty$, a joint density-one fraction satisfies
  $$J\sqrt{D} \ge \frac{H^{7/2 + 3/(2k)}}{(\log H)^{1/2}\,w(P)}.$$

---

## 3. Sharp $r^4 / \log r$ Counterfamily on Fixed Kernel $D = 626$

- **`BalancedPadicLattice.balanced_level_lower_bound`** proves unconditionally (without transcendence theory) that for any prime $p$ and any compatible $p$-adic sequence $\beta: \mathbb{N} \to \mathbb{Z}$, every primitive vector $(x_0, y_0)$ of exact valuation $E$ with $x_0^2 + y_0^2 \le 2p^E$ produces a shifted level $e^* \ge E$ where every nonzero $(u, v)$ with $p^{e^*} \mid u + v\beta(e^*)$ satisfies $p^{e^*} \le p^2(u^2 + v^2)$.
- Applied to the certified rank-2 Mordell–Weil basis $(P, Q)$ of $E_{626}$ at the good ordinary prime $p = 5$ ($\#E_{626}(\mathbb{F}_5) = 4$), Gauss reduction gives $(x, y) \equiv (1, 0) \pmod 4$ with $5^{e^*+1} \mid rs$ and $\log r \ll 5^{e^*}$, upgrading Round 135's fixed-kernel $D = 626$ bound from $J\sqrt{626} \ll r^4/\sqrt{\log r}$ to $J\sqrt{626} \ll r^4/\log r$.

---

## 4. Unramified-at-$p$ Mordell $\mathbb{Q}$-Curve over $\mathbb{Q}(\sqrt{D})$

- **`MordellQCurve.discriminant_eq`**, **`j_invariant_eq`**, and **`q_curve_isomorphism`** certify that for any $c, W, D, Y$ with $c^2 W^6 + 1 = D Y^2$ and $s^2 = D$, the elliptic curve
  $$E_1 : y^2 = x^3 - 3 c^2 W^2 x + 2 c^2 Y s$$
  over $\mathbb{Q}(\sqrt{D})$ has constant discriminant $\Delta(E_1) = -1728 c^4$ (independent of $D$, $Y$, $W$, and every moving prime $p \mid Y$), integral $j$-invariant $-1728(c W^3)^2$, and is a $\mathbb{Q}$-curve isomorphic over $\mathbb{Q}(\sqrt{D}, i)$ to its Galois conjugate via $(x, y) \mapsto (-x, iy)$.
