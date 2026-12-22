# Integer abc

**[Read the paper](integer-abc.pdf)** · **[Lean proof](lean/IntegerABC.lean)** · [Verify the proof](lean/README.md) · [TeX](integer-abc.tex)

For every $\varepsilon>0$ there is a constant $C_\varepsilon>0$ such that all nonzero integers with $a+b+c=0$ and $\gcd(a,b)=1$ satisfy

$$
\max(|a|,|b|,|c|) < C_\varepsilon\,\operatorname{rad}(abc)^{1+\varepsilon}.
$$

This quantitative derivation uses the polynomial and tensor results from [OpenAI’s December 2026 preprint](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026). The radical counts each prime factor once.

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft

[Everything else](everything-else/README.md) · [Triangle proofs and computations](https://github.com/mlenarciak/abc/tree/triangles-v1.0.1/triangles)

> *stay kind, stay humble, stay curious. its a brave new world.*
