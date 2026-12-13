# How much of a mean can the mask capture?

[Lean proof](MomentThreshold.lean) · [Verification](VERIFICATION.txt) · [Paper 00W, Section 5](../../papers/interpolation-and-the-abc-index.pdf)

Let $X,U$ be nonnegative random variables on a finite probability space. Assume $U\le1$, $\mathbb E U\le p$, $\mathbb E X=1$, and $\mathbb E X^2\le M$ where $0<p\le1/2$. The conclusion $2\mathbb E[UX]<1$ holds for every such law exactly when

$$4 M p(1-p)<1.$$

The proof uses the sum of two squares and a matching distribution on two points. At $M=3$ this allows $p=11/120$. The signed proof in Paper 00W still uses $p=1/100$. No assertion is made that every abstract law arises from the rows of an integer matrix.

## Reproduce the check

This file uses only Mathlib. Follow the [Linux setup](../README.md#reproduction-on-linux) through the Mathlib cache step. From this directory use an isolated copy with that environment.

```sh
testdir=$(mktemp -d)
cp MomentThreshold.lean "$testdir/"
(cd "$work/mathlib4" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean -DwarningAsError=true -DautoImplicit=false -R "$1" \
    -o "$1/MomentThreshold.olean" "$1/MomentThreshold.lean"
  leanchecker --verbose MomentThreshold
' sh "$testdir")
```

The two named declarations depend on propositional extensionality, classical choice and quotient soundness. The verification record is a module replay against its imports.
