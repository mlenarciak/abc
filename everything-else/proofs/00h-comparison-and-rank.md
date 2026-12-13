# 00H. One determinant, many primes and a sharp rank bound

These results probe a possible simplification of the [comparison in the integer proof](00g-from-local-savings-to-integer-abc.md). They can be used separately from abc. The signed inequality in this project still uses the geometric tensor theorem of [OpenAI](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1).

## When one determinant works

[Paper 00H](../papers/one-determinant-and-many-primes.pdf) · [TeX](../papers/one-determinant-and-many-primes.tex)

Let $W$ have $w$ independent integral columns and let $S_0,\ldots,S_h$ be integral matrices of the same size, with the same number of rows as $W$. Write $E=[S_1-S_0,\ldots,S_h-S_0]$, $k=\operatorname{rank}[W,E]-w$ and $t=\operatorname{rank}[W,E,S_0]-w-k$ over $\mathbb Q$. Select $k$ new directions from $E$ and then $t$ from $S_0$.

* Let $C$ be the lcm of the entry contents of the alternatives. At a given prime one can use whichever alternative gives the strongest divisibility.
* Let $P$ be the lcm of the moduli at which each selected difference can be replaced by an integral vector in the rational span of $W$, with the same reduction.

Every full column minor of the resulting matrix is divisible by $C^t P^k$, even when the primes overlap. Changing the alternative and changing the representatives preserve **the same determinant**. This explains why the valuations add. The archimedean cost and the role of the common kernel are in Sections 2–3. Section 4 attains the leading powers by polynomial remainders. The application to ordinary jets in Section 5 diagnoses a rank loss in one route to a simpler proof.

## The limiting constant for a single matrix

[Paper 00J](../papers/entropy-and-placewise-rank.pdf) · [TeX](../papers/entropy-and-placewise-rank.tex)

Take an integral $m\times n$ matrix over a number field of rank $r>0$ with entries of size at most $e^{10h}$ at infinity. At each place allow a different matrix of rank at most $d$ with maximum entry error at most $e^{g_v}$. The finite support, normalization and integrality conventions are those of [HeightPrice.Menu](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/HeightPrice/Spec.lean#L24). Suppose

$$
0<\zeta\le1,\qquad \zeta h\ge16,\qquad
\log(mn)\le\zeta h/8,\qquad \operatorname{mean}(g)\le-\zeta h/2 .
$$

Then $d>0$. If $d<r$, put $\mathcal E(r,d)=r\log r-d\log d-(r-d)\log(r-d)$. One gets the strict bound

$$
\frac{15}{32}r\zeta h < d(10+\zeta/2)h+\tfrac12\mathcal E(r,d).
$$

A rotation into the local kernel, followed by separate rescaling of its two column blocks, gives the entropy term. A further strict improvement accounts for energy lost on the complementary block. At fixed $\zeta$ the best possible limiting ratio $r/d$ as $h\to\infty$ is

$$
K(\zeta)=\frac{16}{15}\left(1+\frac{20}{\zeta}\right).
$$

The upper bound works over every number field. Rational examples approach it. At finite height the ratio can already exceed $K(\zeta)$ at $r=23$, $d=1$, the first possible rank since $K(1)=112/5$.

## Integer matrices near equality

[Paper 00K](../papers/integer-matrices-near-the-entropy-bound.pdf) · [TeX](../papers/integer-matrices-near-the-entropy-bound.tex)

For every rational $k=b/a>112/5$ the construction over $\mathbb Q$ has $N=kd$ **exactly** along a sequence, determinant one and total slack $O_{a,b}(d^{-3/2})$ in the entropy inequality. Here $\zeta$ varies and approaches $320/(15k-16)$. The proof uses paths of two successive lengths and pairs of integral shears. No limit in the choice of number field is needed.

Conversely, sufficiently small total slack forces exact identities between the signs of the matrix and of the error. This gives arithmetic restrictions on the dimensions. A separate exact problem asks for the least possible largest absolute entry of a nonsingular integer matrix of order $N$ admitting a rank-at-most-$N/2$ approximation with entry error at most $N^{-8}$. For $N=2,18$ and $N=2q^4$ with $q$ an odd prime power the answer is $N^7/2+1$. These half-rank examples address an approximation problem with different parameters from the preceding limiting ratio.

## Scope of verification

The [Lean guide](../upstream/comparison/README.md) lists the formal results, scripts and boundaries. In particular the asymptotic constructions, sign rigidity and half-rank optima have written proofs. Finite tests check identities in those proofs. Sharpness for the relaxed matrix hypotheses leaves open improvements that exploit the extra structure of the tensors in abc. We make no priority claim for these results.
