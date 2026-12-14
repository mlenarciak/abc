# Exact rounding of degrees for inverse Witt units

[Paper](../../../papers/witt-rounding.pdf) · [TeX](../../../papers/witt-rounding.tex) · [Lean equivalence](WittStretchMain.lean) · [Counterexamples](WittStretchLower.lean) · [Verification](VERIFICATION.txt)

Start with [the two-degree theorem](../README.md) at length $h+2$. Write the principal unit as $1+V(Z)$ and its inverse as $1+V(T)$, where $V$ is Verschiebung. Give $Z_i$ and $T_i$ weight $p^i$. This divides the original weights by $p$.

Suppose $Q(Z)=R(T)$ with weighted degree bounds $n,m$. In any monomial of $Q$ write $k$ for the exponent of $Z_h$ and $r$ for the exponent of $Z_0$ reduced modulo $p$. For $1\le j\le h$, the bound

$$
\left\lfloor\frac{n-r}{p^j}\right\rfloor+
\left\lfloor\frac{m-r}{p^j}\right\rfloor
\ge (h+2)p^{h-j} k
$$

holds for every such pair over an infinite field of prime characteristic $p$ **if and only if** $j\le p^{h-j}$. A two-term polynomial with $k=1$ and $r=0$ disproves each larger choice. At $h=4$ the largest valid $j$ is two in characteristic two and three in characteristic three.

## Read the argument

* [Multiplication by a constant unit](WittStretchAction.lean) leads to [two equations for the exponents](WittStretchGap.lean).
* [The cut in the coordinates](WittExactStair.lean) and [the binomial digits](WittExactDigits.lean) give [an interval of missing terms](WittExactGap.lean).
* [The endpoint congruence](WittExactModulus.lean) rules out losing a full unit in the two divisions.
* [The converse](WittStretchLower.lean) cancels two terms of the same inverse weight. [The final statements](WittStretchMain.lean) include divisibility at equality.


## Verify

Use the [pinned Mathlib checkout from the parent guide](../README.md#verify). In the same shell, from this directory run

```sh
python3 -B verify.py --sources
python3 -B check_rounding.py
python3 -B verify.py --mathlib "$work/mathlib4" --fresh
```

The first command checks the 28 sources in the parent directory and the 36 here. The second runs [finite polynomial tests](numerics.txt) in characteristics 2, 3, 5 and 7. It also checks ten explicit counterexamples. The third builds all 64 modules in a clean directory, checks the axiom reports in [both](../AuditWitt.lean) [audits](AuditRounding.lean) and replays the proofs twice. The second replay starts from an empty environment.

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
