# A Bonferroni remainder for finite unions

[One-file Mathlib change](https://github.com/mlenarciak/mathlib4/commit/3353fa4e0c45d9868ab839c66fa2ffd9c78b0292) · [Lean examples](BonferroniTests.lean) · [Arithmetic check](bonferroni.py)

Truncate inclusion–exclusion after intersections of size $k$. A point belonging to $m>0$ sets contributes exactly $(-1)^k\binom{m-1}{k}$ times its weight to the difference between the union sum and that truncation. Repeated sets are allowed. The identity works in any additive commutative group. The sign gives the two Bonferroni inequalities for nonnegative weights in an ordered group.

This AI-assisted contribution is on a [review branch](https://github.com/mlenarciak/mathlib4/tree/review/bonferroni-remainder) of a fork. It has not been submitted to upstream Mathlib. The [contribution guidance](https://mathlib.org/contribute/index.html#use-of-ai) applies to any submission. Neither this fork nor its newer Lean version is needed by the integer abc proof.

## Reproduction on Linux

Start here with Elan and Python 3 installed.

```sh
tests="$PWD"
python3 -B bonferroni.py
work=$(mktemp -d)
git clone --branch review/bonferroni-remainder --single-branch \
  https://github.com/mlenarciak/mathlib4.git "$work/mathlib4"
cd "$work/mathlib4"
git checkout --detach 3353fa4e0c45d9868ab839c66fa2ffd9c78b0292
lake exe cache get Mathlib.Combinatorics.Enumerative.InclusionExclusion Mathlib.Algebra.Order.Group.Int
lake --wfail build Mathlib.Combinatorics.Enumerative.InclusionExclusion Mathlib.Algebra.Order.Group.Int
lake env leanchecker --verbose Mathlib.Combinatorics.Enumerative.InclusionExclusion
lake env lean -DwarningAsError=true "$tests/BonferroniTests.lean"
```

The Python script checks 82,254 truncations, including signed weights and empty families. The Lean examples check repeated indices and an empty index set. These are targeted checks against the fork's pinned Lean 4.37.0-rc2.
