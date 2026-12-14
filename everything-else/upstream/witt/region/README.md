# Degree pairs and scalar separation

[Degree pairs for inverse Witt units](../../../papers/witt-degree-pairs.pdf) · [TeX](../../../papers/witt-degree-pairs.tex) · [Audit](lean/AuditScalar.lean) · [Verification](VERIFICATION.txt)

Start with the [nine-page proof](../frontier/README.md) for the exact degree criterion. The longer paper develops the argument from the [sum bound](../README.md) and [rounding theorem](../rounding/README.md). It treats the small lengths separately and derives the full classification by recursive separation of scalar powers. Both proofs hold over infinite fields of prime characteristic. The results describe local polynomial degrees.

The main Lean theorems are [region_iff and frontier_iff](lean/WittTopMain.lean) and [minimum_iff](lean/WittTopMinimum.lean) in the namespace `ABCHeight.WittArc`.

## Scalar separation

[Scalar separation in inverse Witt coordinates](../../../papers/scalar-separation.pdf) · [TeX](../../../papers/scalar-separation.tex) · [Lean](lean/WittScalarMain.lean)

Suppose $Z+T+pZT=0$ in length $h+1$. For $1\le t\le h+1$, put $P=p^h$ and $D=tP$. When can we write $Z_0^D=A(Z)-B(T)$ with weighted degrees at most $q,v$? The degree criterion supplies a sufficient condition. For $q<D$ it is also necessary whenever $p\nmid\binom{t-1}{\lfloor q/P\rfloor}$. This covers all $q$ when $t$ has just one nonzero base-$p$ digit. See `Scalar.span_iff` and `Scalar.span_iff_of_power`.

The last theorem in the scalar paper has a written proof. At $t=h+1$ and $q=P$, the least $v$ is $hP-P/p$ if $p\mid h$ and $hP$ otherwise. This calculation lies outside the Lean verification below.

## Verify

Use the [pinned Mathlib checkout](../README.md#verify) in the same shell. From this directory run

```sh
python3 -B verify.py --sources
python3 -B verify.py --mathlib "$work/mathlib4" --fresh
```

The [source manifest](sources.json) selects 192 modules, reusing 62 from the parent and rounding directories. The build runs with warnings as errors, checks 64 axiom reports, replays each module against its imports and replays the entry point with its imports from an empty environment.

To reproduce the seven [finite checks](tests), run

```bash
set -euo pipefail
for file in tests/check*.py
do
    python3 -B "$file" | diff -u "${file%.py}.txt" -
done
```

The scalar check covers 303 minima. The binomial condition covers 263 of them, and all 40 remaining test cases give a strict saving. The test data alone give no general converse.

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
