# UV 120-Degree Triangles, Three-Square Refinement, and Moving Squarefree Kernel


---

## Integer abc and primitive 120-degree triangles

The Lean theorem `Triangle.classicalABC_iff` identifies integer abc with the following statement. For every real ε > 0 there is a positive constant K such that every coprime positive pair a,b for which a² + ab + b² is a square satisfies

$$
(a+b)^2 \le K\,\operatorname{rad}(ab(a+b))^{1+\varepsilon}.
$$

For the reverse implication, start from coprime u > v > 0. Put S = v(2u+v), T = (u−v)(u+v), and divide both by gcd(S,T) to obtain a,b. The gcd divides 3 and the normalized quadratic form is still a square. Writing c = u+v and R = rad(uvc), the two quantitative inequalities checked in `Triangle.normalized` are c² ≤ 6(a+b) and rad(ab(a+b)) ≤ 4c³R. At exponent δ = ε/(4+3ε), the triangle hypothesis gives c⁴ ≤ M(c³R)^(1+δ). Since (1+ε)(1−3δ) = 1+δ, this yields the required ordinary abc exponent after changing the constant. `Triangle.to_abc` includes the equal-input case and both orders of the summands.

`Equivalence.lean` combines this reverse implication with the separately checked [forward proof](../lean/TriangleForward.lean). The equivalent lower exponent 2−η follows by setting 1+ε = 2/(2−η) for 0 < η < 2. The Lean theorem uses the displayed upper-bound formulation.

Run `python3 replay.py` with the sibling forward directory available. The runner compiles with warnings treated as errors, rechecks the generated objects with `leanchecker`, and compares the output to `Triangle.receipt`. The two sides of the equivalence are propositions. The certificate establishes the equivalence without assuming either conjecture.


---

## The forward square-triangle radical estimate

The theorem `TriangleForward.of_abc` states that ordinary integer abc implies the following estimate. For every ε > 0 there is K > 0 such that all coprime positive u,v with u²+uv+v² square satisfy

$$
(u+v)^2 \le K\,\operatorname{rad}(uv(u+v))^{1+\varepsilon}.
$$

Write c=u+v, G=uvc, Q=u²+uv+v² and, after sorting u≤v, Z=(v−u)(2u+v)(u+2v). Lean proves 27G²+Z²=4Q³ and gcd(Q,G)=1. Consequently the summands have gcd at most 108. When Q=k², rad(Q)≤k≤c and Z≤8c³. The height of the sum is between c⁶/2 and 4c⁶; its radical together with the summand radicals is at most 864 rad(G)c⁴. These inequalities give the claimed exponent after rescaling ε. Equal coordinates force u=v=1 by primitivity and then Q=3 fails the square condition.

Run `python3 replay.py` with the project checkout, or set `MATHLIB_DIR` to built mathlib revision `81a5d257c8e410db227a6665ed08f64fea08e997` and put Lean 4.32.0 and leanchecker on PATH.


---

## The triangle abc test with three square parameters

Let $u>v>0$ be coprime, with $3\mid v$ and $u,v,u-v$ all squares. Set $S=v(2u+v)$, $T=(u-v)(u+v)$ and $W=S+T$. The equivalence in `Pythagorean.classicalABC_iff` says that integer abc holds if and only if for every $\varepsilon>0$ there is $K_\varepsilon>0$ such that all these parameters satisfy
$$
 W^2\le K_\varepsilon\operatorname{rad}(STW)^{1+\varepsilon}.
$$

The gcd of $S,T$ divides 3 by the Round 112 triangle identity. Since $v$ is coprime to $T$ and divisible by 3, $S,T$ are coprime. The identity $S^2+ST+T^2=(u^2+uv+v^2)^2$ gives the forward implication from the triangle theorem.

For the converse, write $a+b=c$ and take $r=c$. Choose $s$ from $a,b$ with parity opposite to $c$. Thus $r-s$ is the other summand and no Pythagorean normalization by 2 is necessary. Set $x=r^2+s^2$, $l=(r-s)(r+s)$, $k=2rs$. Both legs are coprime to $x$ and $x^2=l^2+k^2$. If $3\mid rs$, choose $v=k^2$; otherwise $r\equiv\pm s\bmod 3$ and choose $v=l^2$. In either case put $u=x^2$.

The transfer theorem proves
$$
 c^8\le W,\qquad \operatorname{rad}(STW)\le13824\,c^{15}\operatorname{rad}(abc).
$$
Indeed $STW=(xlk)^2(u+v)(2u+v)(u+2v)$. Each of the last three factors is at most $12c^4$, and $xlk=2x(r+s)abc$ with $2x(r+s)\le 8c^3$. For the desired abc exponent $1+\varepsilon$, evaluate the structured triangle bound at $\delta=\varepsilon/(16+15\varepsilon)$ and use $(1+\varepsilon)(1-15\delta)=1+\delta$. All source additions, including $1+1=2$, are included.

Run `python3 replay.py` from this directory. The pinned runner uses the Round 112 source modules, rejects compiler warnings, rechecks compiled objects with `leanchecker`, and compares the output to `Pythagorean.receipt`.


---

## A moving squarefree kernel criterion for integer abc

For positive coprime `u>v` with `3∣v`, write `u=X²`, `v=Y²`, `u−v=Z²`. Put `F=(u+v)(2u+v)(u+2v)` and let `sf(F)` contain each prime of odd valuation exactly once. `TriangleKernel.classicalABC_iff` identifies ordinary integer abc with the following estimate for every such pair and every ε>0, with a constant depending only on ε:

```
(S+T)² ≤ Cε [rad(XYZ) √(F sf(F))]^(1+ε),
S=v(2u+v),   T=(u−v)(u+v).
```

The square root is integral. `parity` computes each exponent of the kernel, `radical_of_repr` gives `rad(m)≤z d` whenever `m=z²d>0`, and `triangle_square_bound` gives `rad(ST(S+T))²≤rad(XYZ)² F sf(F)` even before imposing coprimality or the condition at 3. The forward implication applies R113's radical estimate. In reverse, the R113 parametrization uses only the upper bound `√(F sf(F))≤F`; keeping `rad(XYZ)` retains its saving on the three legs. The quantified reverse proof adapts the bundled R113 source.

Run `python3 replay.py` from this folder. For an extracted copy set `MATHLIB_DIR` to the built pinned checkout and put Lean 4.32.0 and leanchecker on PATH. The runner compiles all bundled modules with warnings as errors, checks each compiled module independently, and compares their output to the receipt.
