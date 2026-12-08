# Balanced Powers, X^2 + 3Y^2 = Z^3, 4X^3 - Y^3 = Z^2, Congruence-Restricted Fourth Powers, and Split Budget


---

## A fixed logarithmic balance threshold suffices for integer abc

For each fixed integer $m≥2$, abc restricted to positive primitive $X+Y=Z$ with **both** $X^m≥Z^{m-1}$ and $Y^m≥Z^{m-1}$ is equivalent to integer abc. The quantifiers in the restricted estimate are the usual ones: for each positive exponent loss there is one constant for all such triples. The balance threshold is exact, with no unspecified factor. [BalancedPower.lean](../lean/BalancedPower.lean)

Given a positive primitive source $a+b=c$, choose $u=\max(a,b)$ and take $(X,Y,Z)=(u^m,c^m-u^m,c^m)$. The Round 11 result `PowerPairs.powered_primitive` proves primitiveness and `PowerPairs.radical_bound` gives $R'≤m c^{m-1}R$. The new declaration `radical_loss` writes the same bound as $c/R≤mZ/R'$. Round 11 instead used the *smaller* summand in its transfer to obtain a near-cusp image and a uniform radical factor two.

The new theorem `balanced_sides` proves $Y≥c^{m-1}$ at every height. It uses $u≤c-1$ and $u^{m-1}≤c^{m-1}$. On the other side $2^m X≥c^m$, so $X≥c^{m-1}$ as soon as $c≥2^m$. Both summands then satisfy the stated balance condition.

In `classicalABC_of_balanced`, given target loss $ε>0$, set $d=m+(m-1)ε$, $δ=ε/d$ and $t=d/m$. If $K_0$ is a restricted constant for $δ$ and $K=\max(1,K_0)$, the proof uses the source constant
$$C=\max\{2^m,\exp(t[\log K+(1+δ)\log m])\}.$$
The first term absorbs every $c<2^m$. The second follows by substituting the radical bound and raising the resulting source inequality to the power $t$.

`balanced_iff_integer` includes the reverse restriction and the existing archive equivalence between positive natural and signed integer abc. All new declarations are in `ABCFanout.BalancedPower`.

## Replay

From the pinned project directory `the archive compile the Round 11 `PowerPairs.lean` into a temporary directory, or reuse its verified olean. With `d` this module’s absolute source directory and `out` the directory holding that olean, run

```sh
lake env bash -c 'export LEAN_PATH="$2:$LEAN_PATH"; lean -DwarningAsError=true -R "$1" -o "$2/BalancedPower.olean" "$1/BalancedPower.lean" && leanchecker --verbose BalancedPower' _ "$d" "$out"
```


---

## A fixed square–cube family equivalent to integer abc

Theorem `ABCFanout.CarrierABC.restricted_iff_integer` equates the archive’s signed integer abc conjecture with abc restricted to positive solutions of
$$X^2+3Y^2=Z^3,\qquad \gcd(X^2,3Y^2)=1,\qquad 35\mid Y,\qquad p\mid Z\Rightarrow p\equiv1\pmod{72}\quad(p\text{ prime}).$$
The restricted assertion means that for every $δ>0$ one constant works for all such solutions, with height $Z^3$ and radical $R'=\operatorname{rad}(X^2\,3Y^2\,Z^3)$. The stronger `restrictedAt_iff_integer` permits the extra requirement $k(3Y^2)≤Z^3$ for any fixed integer $0≤k≤2^{20}$.

For a primitive positive source $u+(c-u)=c$ with $2u≤c$, the theorem `carrier` takes $x=u^{12}$ and $y=c^{12}-x$. Apply the Frey identity to obtain $X=D(x,y)$, $Y=3E(x,y)$ and $Z=K(x,y)$. For each of $p=3,5,7$, Fermat’s theorem forces $p\mid xy(x+y)$ because $p-1\mid12$. These divisibilities ensure primitiveness and $35\mid Y$. Every prime $p\mid Z$ is coprime to $xy(x+y)$ and exceeds three. In the field modulo $p$, the ratio $u/c$ has order $72$ by the cyclotomic order theorem applied to $((u/c)^{12})^2-(u/c)^{12}+1=0$. The separate integer polynomial inequality `thin` uses $4096x≤x+y$ to show $2^{20}(3Y^2)≤Z^3$.

The proof gives the simultaneous height and radical inequalities
$$Z^3≤c^{72},\qquad cR'≤3Z^3R,\qquad R=\operatorname{rad}(u(c-u)c).$$
For target loss $ε>0$, use restricted loss $δ=ε/[72(1+ε)]$. Given its constant $A$, put $B=\max(A,1)$. If $R'≤Z^3$, the restricted bound gives $c≤3BR c^{72δ}$; if $R'>Z^3$, the defect inequality already gives $c≤3R$. A single admissible source constant is $(3B)^{1+ε}$. Swapping the two source summands covers every ordered primitive pair. The reverse implication evaluates integer abc on the displayed triples.

[CarrierABC.lean](../lean/CarrierABC.lean) imports `BalancedPower`, `CyclotomicOrder`, and `FreyTransfer`. From the pinned project directory `the archive with those verified oleans and their dependencies in `out` and this module’s source directory in `d`, use

```sh
lake env bash -c 'export LEAN_PATH="$2:$LEAN_PATH"; lean -DwarningAsError=true -R "$1" -o "$2/CarrierABC.olean" "$1/CarrierABC.lean" && leanchecker --verbose CarrierABC' _ "$d" "$out"
```


---

## Integer abc on the square slice of a binary cubic

For every ε>0 suppose there is a uniform K such that for every primitive pair X>Y>0 and every natural Z satisfying 4X³−Y³=Z²,

    X Z ≤ K rad(XY(X−Y)) X^ε.

The theorem SquareSlice.classicalABC_iff identifies this assertion with the project's Iut.ClassicalABC. On this slice 3X³ < Z² < 4X³, so this is also the radical lower bound of order X^(5/2−ε), after changing the constant.

In the reverse proof, choose the smaller summand a of a+b=c and put p=a⁴, q=c⁴. Reduce the pair (4p(q−p),q²) to (s,t). Its common factor divides 4; 4s≤t and 3 divides st. The identity q²−4p(q−p)=(q−2p)² gives rad(st(t−s)) ≤ 8 rad(abc)c⁷. The second substitution sends (s,t) to (X,Y)=(t(2s³+t³),s(4t³−s³)). Its square witness is Z=2t⁶−10s³t³−s⁶≥t⁶. A finite-field argument proves X and Y coprime at every prime, including 3. Factoring X−Y gives rad(XY(X−Y)) ≤ 24t⁹ rad(st(t−s)). The lower bounds X≥t⁴ and t≥c⁸/4 give the required exponent transfer. To obtain the classical exponent 1+ε the proof invokes the slice bound with δ=ε/(32(1+ε)).

For the forward implication the already checked cubic criterion applies directly and its extra positive integer factor C/rad(C) can be removed. The equivalence leaves the square-slice estimate open.

Run `python3 replay.py` in this directory. A standalone replay takes MATHLIB_DIR pointing to the built revision pinned in the script and the Lean 4.32.0 tools on PATH. The bundled dependencies comprise the project's classical abc definition, its license, and the cubic criterion. Every module is strictly compiled and independently kernel-checked before the output is compared to the receipt.


---

## The square slice with an integral cubic root

The theorem **RationalSlice.Transfer.classicalABC_iff** proves that classical integer abc is equivalent to the following test. For every $\varepsilon>0$ there is $K$ such that
$$
xz\le K\,\operatorname{rad}(xy(x-y))x^\varepsilon
$$
for every coprime $0<y<x$ with $4x^3-y^3=z^2$, $z\ge0$, and an integer root of $r^3-3xr+z=0$. Replacing $z$ by $-z$ negates the root.

The reverse proof first uses the Round 108 compression to get $0<4p\le q$, $\gcd(p,q)=1$, $3\mid pq$, $c^8\le4q\le4c^8$, and $\operatorname{rad}(pq(q-p))\le8c^7\operatorname{rad}(abc)$. It then puts $S=3p^2q$, $T=q^3-p^3$ and applies the square parametrization at $(S,T)$. The resulting $x,y,z$ satisfy
$$
q^{30}\le1024xz,\qquad x\le3q^{12},\qquad
\operatorname{rad}(xy(x-y))\le5000q^{29}\operatorname{rad}(pq(q-p)).
$$
The degree saved in the last inequality comes from repeated copies of $p(2q^3+p^3)$. The proof gives equality of the ordinary radicals of the full product and the reduced product before taking upper bounds. Combining the inequalities gives $x\le3c^{96}$. Choosing the test exponent $\varepsilon/(96(1+\varepsilon))$ recovers the classical abc exponent. The reverse transfer uses positive parameters throughout. The signed polynomial identities hold in arbitrary commutative rings.

## Replay

Run `python3 replay.py`. For an extracted copy set `MATHLIB_DIR` to built Mathlib at commit `81a5d257c8e410db227a6665ed08f64fea08e997` and place Lean 4.32.0 on PATH. The runner compiles all five modules in a clean temporary directory, runs leanchecker on each module, and checks the combined receipt. The bundled Round 108 SquareSlice file exposes its existing lemma `first` by removing its private modifier; its proof is unchanged. The numeric constant 5000 is an upper bound used for convenience.


---

## Integer abc on fourth powers with prime factors one modulo 36

The restricted statement uses the usual exponent $1+\varepsilon$ for the radical. It tests positive primitive additions $U+V=W$ such that $V$ is a square, $W$ is a fourth power, and every prime $p\mid W$ satisfies $p\equiv1\bmod36$.

For an arbitrary primitive addition $a+b=c$ with $a\le b$, the construction puts $D=c^6-a^6$, $F=a^{12}+Dc^6$, and $H=c^6-2a^6$. Then
$$
W=F^4,\qquad V=(c^{18}H)^2,\qquad
U=a^{12}D^2(D^2+2c^{12})(a^{12}+2c^{12}).
$$
The support theorem computes the order of $a/c$ modulo every prime divisor of $F$. The small primes 2 and 3 are excluded by finite-field calculation. Primitivity follows from the identity relating $4F$, $H^2$ and $3c^{12}$.

The quantitative transfer uses $c^{48}\le16W$, $W\le c^{48}$ and $\operatorname{rad}(UVW)\le54c^{47}\operatorname{rad}(abc)$. The exact identity $D=b(a+c)(c^4+c^2a^2+a^4)$ retains the source summand $b$. To recover a given positive abc exponent loss $\varepsilon$, the proof applies the restricted statement with $\delta=\varepsilon/(48+47\varepsilon)$. The standard epsilon and constant quantifiers are those in Iut.ClassicalABC.

Run python3 replay.py. For an extracted copy set MATHLIB_DIR to built Mathlib at commit 81a5d257c8e410db227a6665ed08f64fea08e997 and put Lean 4.32.0 on PATH. The runner compiles the bundled definitions, exact-order certificate, and proof with warnings treated as errors, then replays all three modules in leanchecker and compares the receipt.


---

## A single split factor gives an equivalent integer abc test

Let Q(c,a) = c²+ca+a² and R = rad(abc). The theorem `SourceBudget.classicalABC_iff` identifies ordinary positive integer abc with the following estimate: for every real ε > 0 there is K > 0 such that every primitive positive addition a+b=c satisfies

$$
c^3 \le K\,[R\,\operatorname{rad}(Q(c,a))]^{1+\varepsilon}.
$$

Either summand can serve as a. There is no ordering or height restriction.

The forward proof reuses the included R108 cubic theorem. Its bound controls c·(Q/rad Q) times a positive integer. Multiplication by rad Q recovers cQ ≥ c³. For the reverse implication, rad Q ≤ 3c², and R·rad Q ≤ 3c⁵. Applying the test with δ = ε/(5(1+ε)) and isolating c yields c ≤ K′ R^(1+ε).

Run `python3 replay.py`. The runner checks the actual project definition `Iut.ClassicalABC`, the cubic dependency and the new equivalence in fresh temporary storage. A separate checkout requires built mathlib revision `81a5d257c8e410db227a6665ed08f64fea08e997` and Lean 4.32.0 with leanchecker on PATH.
