# A sharp degree bound for inverse Witt units

[Paper](../../papers/inverse-witt-units.pdf) · [TeX](../../papers/inverse-witt-units.tex) · [Lean theorem](WittPrincipal.lean) · [Equality cases](WittAttainment.lean) · [Verification](VERIFICATION.txt)

Let $U$ be a principal unit of length $s\ge2$ in the $p$-typical Witt ring of an infinite field of characteristic $p$. Give $U_j$ weight $p^j$. Suppose $Q(U)=R(U^{-1})$ and let $k$ be the degree of $Q$ in $U_{s-1}$. Then

$$
\deg_p Q+\deg_p R\ge s p^{s-1} k.
$$

Every $Q=U_{s-1}^k$ attains equality. At length three the two degrees are $p^2 k$ and $2 p^2 k$. Over finite fields the result still applies to formal polynomial identities after scalar extension. Equality of values on the finite set of points alone is insufficient.

## Read the proof

In Lean, the polynomial variable with index $j$ denotes $U_{j+1}$, and $s=h+2$. The predicate `Presents` expresses agreement on inverse pairs of full Witt vectors. Only a finite prefix is used in each polynomial. The theorem `ABCHeight.WittArc.two_weights` applies to every monomial of $Q$ and even allows $R$ to use later coordinates. The proof of `ABCHeight.WittArc.attains` constructs the inverse polynomial.

The [simultaneous vanishing argument in OpenAI’s abc paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L960-L1053) motivated the question. This proof imports only Mathlib and the local files here. The [integer abc derivation](../../../lean/IntegerABC.lean) is separate.

The [exact rounding theorem](rounding/README.md) characterizes how many base-$p$ places can be discarded separately from the two degree bounds.

The [full classification](frontier/README.md) gives a digit test for every pair of degree bounds, with a direct proof in nine Lean modules. The [extended proof](region/README.md) includes separate results on scalar powers. The [mixed degree theorem](mixed/README.md) gives an exact test through four slots for every prime, through five for $p=3$ and through six for $p=2$.

[Three shifts and exponential Witt length](length/README.md) studies the local vanishing requirements for the auxiliary polynomial in the integer $abc$ proof. [Amplitude descent](descent/README.md) gives stronger estimates, including a proof of the polynomial bounds in Lean.

## Verify

From this directory, with Python 3.10 or later and the standard Lean toolchain manager installed, run

```sh
python3 -B check.py --sources
python3 -B check_witt.py
work=$(mktemp -d)
git clone --filter=blob:none https://github.com/leanprover-community/mathlib4.git "$work/mathlib4"
git -C "$work/mathlib4" checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
(cd "$work/mathlib4" && lake exe cache get)
python3 -B check.py --mathlib "$work/mathlib4" --fresh
```

The first command checks the source hashes. The second reconstructs the inverse using ghost polynomials and runs [303 exact rank tests](numerics.txt). The last command builds all 28 modules in a clean temporary directory, checks [16 axiom reports](AuditWitt.lean), replays every module against its imports and then replays the entry point with its imports from an empty environment.

Max Lenarciak · [dltviaggi.it](https://dltviaggi.it) · AI-assisted research draft
