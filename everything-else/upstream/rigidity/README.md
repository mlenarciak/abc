# How many Witt coordinates does a mask need?

[Eight-page note](../../papers/filiform-rigidity.pdf) · [TeX](../../papers/filiform-rigidity.tex) · [Audit](AuditRigidity.lean) · [Verification](VERIFICATION.txt)

For a prime $p$ and length $s\ge2$, put $d_s=1+s(s+1)/2$. The [filiform construction](../filiform/README.md) uses $d_s$ coordinates. What forces that number?

## Integer actions

For any action of the integer mask group, suppose $A(p)$ and $B(p)$ fix a point but $C(p^{s-1})$ moves it. The stabilizer is then exactly $\langle A(p),B(p)\rangle$. Even on an infinite set the orbit has exactly $p^{d_s}$ points. The hypotheses on the action must be checked before applying this statement.

* [Central and leading coefficient restrictions](FilRigidCore.lean)
* [The exact stabilizer](FilRigidForcing.lean)
* [Transversals and the lower bound](FilRigidOrbit.lean)
* [The exact count](FilRigidExact.lean), theorem `ABCHeight.Filiform.Rigidity.orbit_exact`

## Geometric quotients

Section 2 is a written proof. It classifies dilation-stable subgroups on geometric points and computes the dimension of their quotient, allowing inseparability. With $p>s$ and central separation, the prescribed scalar path through $m$ distinct nodes forces at least $d_s$ coordinates if $m\lfloor (p-1)/s\rfloor>p-1$. With the same tests on both generators the subgroup itself is forced. Dropping the path tests allows $2s$ coordinates.

These restrictions apply under the stated group, homogeneity and order hypotheses. They leave open other methods of proving the effective inequality.

## Reproduction

Follow the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From `upstream/` run

```sh
python3 -B -u verify.py --rigidity --openai "$work/math" --mathlib "$work/mathlib4" --workers 2 --fresh
```

The [24-file manifest](sources.json) includes five modules in this directory, six from [filiform](../filiform/) and thirteen from [OpenAI's proof](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1). The checker verifies the sources, requires warnings to be errors, checks nine axiom reports and runs both kernel replays.

In this directory run the two finite tests with Python 3.11 or newer and assertions enabled.

```sh
python3 -B check_rigidity.py
python3 -B check_stabilizers.py
```

The [first test](finite.txt) checks 259,732 coset representatives and 81 carry systems. The [second](stabilizers.txt) enumerates all 18 stable subgroups with central separation in the prime subring at $s=2$, $p=3$. It tests the classification, normal form and the linear forms that rule out interpolation at four parameter pairs. These finite checks supplement the proofs.
