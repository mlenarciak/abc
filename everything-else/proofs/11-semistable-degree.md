# A congruence at 797 and a family with degree exponent 7/6

For $E_b:y^2+y=x^3-x+b$, the invariants are $c_4=48$ and $\Delta=64-27(4b+1)^2$. When $|\Delta|$ is squarefree, the displayed equation is minimal, its conductor is $N=|\Delta|$, and every bad fiber has type $I_1$. Its geometric component group is therefore trivial.

| $b$ | Conductor | Optimal modular degree |
|---:|---:|---:|
| $-8$ | $25883=11\cdot13\cdot181$ | $5736=2^3\cdot3\cdot239$ |
| $-15$ | $93923$ (prime) | $35865=3^2\cdot5\cdot797$ |

The PARI replay checks the singleton rational isogeny classes and irreducibility of the 2- and 3-division polynomials. A stable line would give a rational abscissa of a nonzero torsion point at either prime. PARI computes the degree divided by the squared Manin constant, and the semistable Manin theorem gives absolute constant one. [Numerical replay](../scripts/semistable_primes.gp) · [Česnavičius, Theorem 2.11](https://arxiv.org/abs/1703.02951)

## A global congruence at 797

At squarefree level the optimal modular degree equals the classical congruence number. Thus 797 divides the congruence number in the second row, although it divides neither $93923$ nor $93923^2-1$. There are no weight-two level-one cusp forms to account for the congruence by level raising. [Agashe–Ribet–Stein, Theorem 2.1](https://www.math.fsu.edu/~agashe/math/moddeg3.pdf#page=3)

There is also a nonzero torsion adjoint Selmer class at 797. At 3 the trace is $-3$, so the Frobenius discriminant $-3$ is a nonsquare modulo 797. The residual representation is irreducible. At the $I_1$ prime the Tate parameter has valuation one, giving a nontrivial transvection. Conjugating to a distinct fixed line gives the opposite unipotent subgroup, so the image contains $\mathrm{SL}_2(\mathbf F_{797})$. Restriction to the quadratic subfield of the cyclotomic field remains absolutely irreducible. The residual conductor is already $93923$, the determinant is fixed, and 797 is a good prime in the weight-two crystalline range. A nonunit projector denominator gives a second characteristic-zero eigenpacket at the same residual maximal ideal. Otherwise the localized rational factor would give an integral order in $\mathbf Q_{797}$ containing $\mathbf Z_{797}$, hence exactly $\mathbf Z_{797}$. At the bad prime, the residual transvection forces Steinberg ramification in each such lift, and its inertia coinvariants fix the Steinberg sign. The congruent systems therefore occur in the minimal deformation problem. At the bad prime, the inertia invariants of $\operatorname{ad}^0(T_{797}E)\otimes\mathbf Q_{797}/\mathbf Z_{797}$ are a divisible line, since commuting with primitive unipotent inertia forces the lower-left and diagonal entries to vanish. At the other primes away from 797 the module is unramified. Diamond–Flach–Guo’s minimal congruence-ideal length formula and local comparison therefore give positive Bloch–Kato Selmer length for this discrete module. [Diamond–Flach–Guo, Corollary 7.2 and Theorem 7.15](https://arxiv.org/pdf/2512.02348)

## A positive-density family

Take positive $b\equiv0\pmod{165}$. The irreducible quadratic $-\Delta(165t)$ has no fixed prime-square divisor. At $3,5,11$ its value is $-37$ modulo the prime, at 2 it is odd, and elsewhere it has at most two simple roots modulo the prime. The unconditional quadratic squarefree-value theorem gives positive density within the progression. The good traces at $3,5,11$ are $-3,-2,-5$. Their characteristic polynomials exclude an invariant line at every prime on Mazur’s prime-isogeny list. [Poonen, Theorem 3.2 and low-degree remark](https://math.mit.edu/~poonen/papers/sqfree.pdf#page=3) · [Mazur, Theorem 1](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf) · [Finite arithmetic certificate](../lean/PrescribedFactor.lean)

On each squarefree row the Atkin–Lehner sign kernel has order at least $2^{\omega(N)-1}$. Every element acts on the elliptic parametrization by translation by a rational 2-torsion point, necessarily zero. The map factors through the quotient, so $2^{\omega(N)-1}$ divides its degree. One can force arbitrarily many distinct primes $q\equiv1\pmod{12}$ into $N$ by choosing simple roots modulo $q$, prescribing valuation one modulo $q^2$, and applying the same squarefree theorem after removing their product. For every admissible $N=DM$ with $M$ composite, the Ribet–Takahashi formula gives $\delta_{D,M}=\delta_{1,N}$ since there are no rational prime isogenies and every component order is one. [Yazdani, §2](https://msp.org/ant/2011/5-1/ant-v5-n1-p02-s.pdf) · [Pastén, §6.2](https://arxiv.org/pdf/1705.09251#page=25)

Along these rows the common degree satisfies $\delta=N^{7/6+o(1)}$. In unitary normalization, Rankin–Selberg unfolding gives $\delta=N L(1,\operatorname{Sym}^2 E)/(2\pi\Omega)$, with $\Omega$ the Euclidean period area. At each Steinberg prime the Euler correction cancels the level-volume factor $1+1/p$. Since $j=48^3/\Delta\to0$, the period shape stays compact and $\Omega\asymp N^{-1/6}$. The symmetric-square conductor is $N^2$. Watkins’s lower bound and Li’s upper bound give $L(1,\operatorname{Sym}^2 E)=N^{o(1)}$. The examples allow unbounded divisibility while keeping the degree polynomial on this family. These comparisons alone give no polynomial upper bound in general. [Period replay](../scripts/squarefree_degree.gp) · [Watkins, Lemma 3.4](https://arxiv.org/pdf/math/0408126#page=8) · [Li, Theorem 2](https://arxiv.org/pdf/0904.0850#page=7)


## Five classical Frey and Hall controls

| Curve (Cremona) | Degree to the specified target | Optimal degree |
|---|---:|---:|
| 1680p5 | 24,576 | 3,072 |
| 3360q1 | 107,520 | 107,520 |
| 9840z5 | 294,912 | 36,864 |
| 29376dw1 | 5,280 | 5,280 |
| 29376ei1 | 25,920 | 25,920 |

The first three targets are $y^2=X(X-1)(X+b)$ for $b=2400,4374,6560$. They have full rational 2-torsion. In the last two rows the Hall inputs are $(52,375)$ and $(5234,378661)$. Both give the identical list of (bad prime, minimal discriminant valuation, rational Tamagawa number), namely $(2,6,1),(3,3,1),(17,1,1)$. Their modular degrees have different 3-adic valuations, 1 and 4. PARI independently computes the normalized degrees. The pinned Cremona tables identify the optimal representatives and give Manin constant 1 for the five specified targets. The extra 3-power persists with these three local invariants held fixed. [Numerical replay](../scripts/frey_hall.gp) · [Cremona degree tables](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/alldegphi) · [Optimality and Manin constants](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/opt_man)


For a fixed minimal deformation problem at an admissible odd coefficient prime, the congruence-ideal length is a length in the **torsion** adjoint Selmer group with the specified local conditions. The comparison at 797 verifies those hypotheses individually. At squarefree $N$, the degree–congruence equality itself holds integrally, including at 2 and 3. A general bound on the lengths at the small primes and their sum with the contributions of all other congruence primes is still missing. Unbounded 2-adic valuation and the occurrence of a large irreducible prime establish two possible sources of divisibility. These comparisons do not control the size of the remaining factors under mod-2 and mod-3 irreducibility. The direct application of [integer abc](00-effective-abc.md) to the benchmark avoids this issue. [Agashe–Ribet–Stein, Theorem 3.6](https://www.math.fsu.edu/~agashe/math/moddeg3.pdf#page=8) · [Diamond–Flach–Guo, Theorem 7.15](https://arxiv.org/pdf/2512.02348#page=91)
