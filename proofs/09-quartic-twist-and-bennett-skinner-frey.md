# Quartic-Twist Modular-Degree Reduction, Exact Polarization Identity, and the $(2,2,\infty)$ Bennett–Skinner Frey Curve

This note summarizes the latest verified theorems and obstructions on the Mordell benchmark
$$x = 29^b, \qquad b = 227 + 256j \quad (j \ge 0), \qquad 169x^2 + 1 = DY^2 \quad (D = 2d \text{ squarefree}),$$
where an exceptional prime $p^2 \mid 169x^2 + 1$ with $p^4 \ge x^3$ forces $D^2 \le 170^2 x$ (certified in [`lean/BenchmarkDescent.lean`](../lean/BenchmarkDescent.lean)). **Current status:** all reductions below are conditional on an open pointwise modular-degree upper bound; full integer `abc` and benchmark finiteness remain open.

---

## 1. Exact Polarization Identity and Quartic-Twist Reduction on the Cube-Section Curve $E_0$

For $b = 3m + t$ ($t \in \{0,1,2\}$, $W = 29^m$, $c = 13\cdot 29^t$, $u = 13x = cW^3$), twisting the Mordell $\mathbb{Q}$-curve $E_1 / \mathbb{Q}(\sqrt D)$ ([`lean/MordellQCurve.lean`](../lean/MordellQCurve.lean)) by $\sqrt D$ gives the rational elliptic curve
$$E_0/\mathbb{Q} : y^2 = x^3 - 3c^2 W^2 D x + 2c^2 Y D^2, \qquad N_0 = 2^8 3^{f_3} 13^2 29^{f_{29}} d^2.$$
Every odd prime $p \mid d$ satisfies $p \equiv 1 \pmod 4$ and Kodaira type $\mathrm{III}$ on $E_0$. Twisting $f_{E_0}$ by a primitive quartic character $\chi$ of conductor $d$ drops the level to $N' = N_0/d$ with nebentypus $\chi^2$ and coefficient field $\mathbb{Q}(i)$.

- **No rational prime isogenies (`lean/IsogenySieve.lean`):** Eight auxiliary primes $\{7, 17, 37, 61, 67, 97, 193, 257\}$ exclude all $12$ primes on Mazur's list uniformly for every $j \ge 0$. Together with coprime imaginary trace witnesses (`lean/QuarticBenchmark.lean`) and commutant/descent algebra (`lean/DescentAlgebra.lean`), the optimal abelian surface $A$ of $J_{\ker\chi^2}(N')$ is $\mathbb{Q}$-isomorphic to the rotation twist $B = (E_0^2)^\chi$, with $\operatorname{End}_{\mathbb{Q}}(A) = \mathbb{Z}[i]$ and exact relative height $h_{\mathbb{Q}}(A) = 2h_{\mathbb{Q}}(E_0)$.
- **Exact modular-exponent identity:** Letting $n$ be the Agashe–Ribet–Stein modular exponent (polarization type $(n,n)$, Magma degree $n^2$, full polarization degree $n^4$), $\delta_0$ the optimal elliptic modular degree of $E_0$, $c_E$ its Manin constant, and $m = a^2 + b^2$ the Néron differential index in the saturated rational Fourier plane:
  $$c_E^2\,\varphi(d)\,n = m\,\delta_0, \qquad m \mid c_E^2 d\varphi(d)^2,$$
  with $v_q(m) = 0$ for all $q \notin \{2,3,13,29\}$ (and $v_{29}(m) = 0$ on the cube class $t = 0$). Independently confirmed via integral Farey cohomology at four $d=5$ controls $N' \in \{80, 90, 110, 140\}$ in [`scripts/voice_surface_controls.py`](../scripts/voice_surface_controls.py) (including singleton-class additive $\mathrm{IV}^*$ at $2^2\parallel 140$ giving $n = 36 = 144/4$ and $m/c_E^2 = 1$).
- **Conditional threshold (`lean/Exponents.lean`, `lean/QuarticBenchmark.lean`):** On $E_0$, $h_{\mathrm{st}}(E_1) = \frac16\log x - \frac12\log\log x + O(1)$, giving thresholds $\theta_0 < 19/12$ on $X_0(N_0)$ over $\mathbb{Q}$ and $\theta < 13/6$ on $n \ll_\varepsilon (N')^{\theta+\varepsilon}$ (with $n/m \gg (N')^{13/6}/(\log N')^2$ on benchmark exceptions).

---

## 2. Sharper Conditional Reduction: The $(2,2,\infty)$ Bennett–Skinner Frey Curve $E_{\mathrm{BS},0}$

Instead of absorbing $x^2$ into a cube, twisting the $(2,2,\infty)$ Bennett–Skinner $\mathbb{Q}$-curve $y^2 = x(x^2 + 2Y\sqrt D\,x + z)$ ($z = 169\cdot 29^{2b}$, $z+1 = DY^2$) directly by $\sqrt D$ produces the globally minimal rational curve
$$E_{\mathrm{BS},0}/\mathbb{Q} : \qquad y^2 = x^3 + 2YDx^2 + zDx,$$
for every $b \ge 1$. It has good reduction at 3 and at each $p\mid Y$ with $p\nmid D$. A prime common to $D$ and $Y$ has type III. For example $b=5603=227+256\cdot21$ gives $z+1\equiv375\pmod{625}$, so 5 divides both.

Certified in [`lean/BennettSkinnerFrey.lean`](../lean/BennettSkinnerFrey.lean) and verified in PARI/GP via [`scripts/voice_bs_check.gp`](../scripts/voice_bs_check.gp):

1. **Exact invariants (`bs_c4`, `bs_discriminant`, `bs_j_invariant`, `bs_dual_discriminant`):**
   $$\Delta_{\min}(E_{\mathrm{BS},0}) = +2^9\cdot 13^4\cdot 29^{4b}\cdot d^3 > 0, \qquad c_4 = 16D(z+4), \qquad j = \frac{64(z+4)^3}{z^2}.$$
   Exact $b$-independent conductors before and after the same quartic twist $\chi$ (Kodaira type $\mathrm{III}$ at $2$ and every $p\mid d$, good at $3$ and at $p\mid Y$ with $p\nmid D$, Steinberg $\mathrm{I}_4, \mathrm{I}_{4b}$ at $13, 29$):
   $$N_{\mathrm{BS},0} = 2^8\cdot 13\cdot 29\cdot d^2 = \mathbf{96{,}512\,d^2}, \qquad N'_{\mathrm{BS}} = \mathbf{96{,}512\,d}.$$
2. **Exact rational isogeny class of size $2$ (`bs_no_extra_two_torsion`, `odd_mazur_excluded_all_j`):**
   $(0,0)$ generates a $2$-isogeny to $\widehat E_{\mathrm{BS},0}: y^2 = x^3 - 4YDx^2 + 4Dx$ ($\Delta_{\min} = +2^{15}\cdot 13^2\cdot 29^{2b}\cdot d^3$, $\operatorname{area}(\widehat E_{\mathrm{BS},0}) = \frac12\operatorname{area}(E_{\mathrm{BS},0})$). Since $D > 1$ is squarefree, neither $4D$ nor $16zD$ is a square, ruling out full $2$-torsion and rational $4$-isogenies on both curves. Just **three** primes $\{7, 17, 257\}$ ($29^{512} \equiv 1 \pmod q$, independent of $j$) exclude all $11$ odd primes on Mazur's list uniformly for every $j \ge 0$.
3. **Threefold height gain and relaxed conditional thresholds (`rational_threshold_nine_quarters`, `frey_two_clears_benchmark`, `surface_threshold_seven_halves`, `surface_two_gives_full_abc_exponent`):**
   $$\operatorname{area}(E_{\mathrm{BS},0}) = \left(\frac{\pi}{\sqrt 2} + o(1)\right)\frac{\log(13x)}{13x\sqrt d}, \qquad 2h_{\mathbb{Q}}(E_{\mathrm{BS},0}) = \log x + \frac12\log d - \log\log x + O(1).$$
   - **Directly on $X_0(96512 d^2)$ over $\mathbb{Q}$ (no abelian surface needed):**
     $$\delta_0(E_{\mathrm{opt}}) \gg \frac{N_{\mathrm{BS},0}^{9/4}}{(\log N_{\mathrm{BS},0})^2 \log\log N_{\mathrm{BS},0}}$$
     on benchmark exceptions. Thus **$\theta_0 < 9/4$** settles the benchmark directly over $\mathbb{Q}$ — in particular, **Frey's classical rational conjecture $\delta_0 \ll_\varepsilon N^{2+\varepsilon}$ clears the benchmark with $N^{1/4}$ room to spare** and yields $D \gg_\varepsilon x^{2/3-\varepsilon}$.
   - **On the quartic-twist surface $A_{\mathrm{BS}}$ of $J_{\ker\chi^2}(96512 d)$:** With bounded imaginary Fourier gcd ($b\mid 2$ for $j\equiv 0,1\pmod 3$ via $q=61$, $b\mid 4$ for $j\equiv 2\pmod 3$ via $(67,577)$),
     $$\mu(A_{\mathrm{BS}}) \gg \frac{(N'_{\mathrm{BS}})^{7/2}}{(\log N'_{\mathrm{BS}})^{O(1)}}$$
     on benchmark exceptions, relaxing the surface threshold from $13/6$ to **$\theta < 7/2$** (with $\theta = 2$ yielding full `abc` strength $D \gg_\varepsilon x^{2-\varepsilon}$).

---

## 3. Exact Pell Index One, Gauss-Genus Sharpening, and Verified Obstructions

- **Pell index one (`lean/PellIndex.lean`) and Gauss-genus lower bound (`scripts/voice_bs_check.gp`):** For every $U = 13^a 29^b$ ($a,b \ge 0$) with $U^2 + 1 = DY^2$, $U + Y\sqrt D$ is the fundamental unit of $\mathbb{Z}[\sqrt D]$ (index $1$, regulator $R_D = \operatorname{arsinh} U$; extending the $a=1$ case, with sharpness counterexamples $7 = \operatorname{Re}((1+\sqrt 2)^3)$ and $41 = \operatorname{Re}((1+\sqrt 2)^5)$). Because $\operatorname{Norm}(U+Y\sqrt D) = -1$ gives $h_K = h_K^+$ and $\operatorname{disc}(K) = 4D = (+8)\prod_{p\mid d}(+p)$ has $\omega(d)+1$ positive prime discriminants, Gauss genus theory gives $2^{\omega(d)} \mid h_K$, sharpening the unconditional lower bound to
  $$D \gg 4^{\omega(d)}\left(\frac{\log(2U)}{\log\log(3U)}\right)^2.$$
- **Verified structural obstructions on the remaining upper bound:**
  1. *Scalar / higher-rank `TwistedLattice` conservation (`lean/Scalar.lean`):* No rank-1 or small-rank lift ($\dim V \ll N^{1-\varepsilon}$) avoids exact index/Gram-volume cancellation on a single eigenline.
  2. *No Jacquet–Langlands transfer along $d$:* Since $p\equiv 1\pmod 4 \implies \mu_4\subset\mathbb{Q}_p^\times$, both $f_0$ and $f_\chi$ are reducible principal series at every $p\mid d$.
  3. *Adjoint-twist invariance and pure-newspace global Selmer obstruction (`scripts/voice_check.gp`, `lean/LocalObstruction.lean`, `lean/PrescribedFactor.lean`):* $\operatorname{Ad}^0(\rho_{f_\chi}) \cong \operatorname{Ad}^0(\rho_{E_0})$ leaves the Bloch–Kato adjoint Selmer group and inverse-period height factor untouched. At squarefree dropped level $N' = 905 = 5\cdot 181$ ($N_0 = 4525$, zero oldforms), the pair $E_1 = [1,0,1,-21,-37]$ ($\deg 352 = 2^5\cdot 11$) and $E_2 = [1,0,0,7,2]$ ($\deg 224 = 2^5\cdot 7$) share identical local Kodaira, Tamagawa, conductor, split-multiplicative $a_{181}=+1$, and $|\Delta|=22625$ invariants at every finite prime, full $\mathrm{GL}_2(\mathbb{F}_\ell)$ residual images, and Sturm-certified pure-newspace congruences $f_1 \equiv f^{(3)} \pmod{(11, y^2+1)}$ and $f_2 \equiv f^{(3)} \pmod{(7, y^2+1)}$, exhibiting a purely global Bloch–Kato adjoint Selmer prime $\ell=11$ invisible to local data and $L(1,\operatorname{Sym}^2)$ bounds.
  4. *$29$-adic, $S$-unit, and spectral walls:* Direct and $\mathbb{Z}[i]$-lifted $29$-adic linear forms in logarithms remain locked at $h(K_4)R(K_4)\ll\sqrt D\log D$; on $t=0$, $E_{0,\mathbb{Z}_{29}}$ depends solely on $b$ independently of how $1+169\cdot 29^{6k}$ factors into $DY^2$; and Petersson/Kuznetsov trace formulas weight by $1/P(g) = (N')^{-1+o(1)}$, independent of $\operatorname{vol}(E_0)$.
