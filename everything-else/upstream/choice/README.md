# A finite list of local approximations

[Lean declarations](ABCWrittenChoice.lean) · [Verification](VERIFICATION.txt) · [Matrix results](../../proofs/00r-matrix-loss.md)

For a tensor over a number field, choose a local approximant at every place from a fixed finite list. Write $w$ for the width, $p$ for the common upper bound for the prices of the selected approximants, and $H$ for binary entropy in natural logarithms. Under the hypotheses of [finite_choice](FiniteChoice.lean#L59-L69), the price of the original tensor is at most

$$
p+w\frac{H(\theta)}{\theta},\qquad \theta=\frac{\sigma}{2(\sigma+20)}.
$$

[WrittenChoice](WrittenChoice.lean#L83) proves that the coefficient of $w$ is strictly less than $\log(3/(2^\theta-1))$. This comparison keeps the two separate positive-part bounds of the written proposition. [SeparateNorm](SeparateNorm.lean#L93) handles the norms.

From [the verifier directory](../README.md), use the same checkouts and versions as for the other Lean 4.34.1 proofs.

```sh
python3 -B verify.py --openai /path/to/math --mathlib /path/to/mathlib4 --choice --fresh
```

[The manifest](sources.json) records 271 modules. This extends [the 267-module proof](../width/) by four files. Lean printed the axiom dependencies of 25 declarations. The two exact arithmetic tests in [checks](checks/) are separate from this formal proof. They check numerical inequalities and examples for the written matrix arguments.
