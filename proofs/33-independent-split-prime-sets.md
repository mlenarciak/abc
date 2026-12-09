# Choosing two sets of split primes independently

In the coset of Note 29, each prime has a label in the image $V$ of the Rédei matrix. Put $k=\dim V$ and $h=2^k$. For distinct primes with labels $a,b$, the two benchmark twists both retain minimal 2-Selmer groups exactly when $B(a,b)=0$, for a fixed nondegenerate pairing $B$ on $V$. At $b=1$ the original limiting proportion is $5/8$. By choosing a separate residue restriction for each of the two primes we can raise it to **$7/9$ on a set of relative density $9/16$**. In the new set any joint central-value lower bound holding on strictly more than $2/9$ of pairs overlaps the passing set in the limit. [Original pair criterion and size threshold](29-split-prime-twists.md#a-lower-bound-on-half-of-the-candidate-pairs-would-suffice)

## Construction and counts

Fix coordinates $x$ for the first prime and the dual coordinates $y$ for the second prime, so $B(a,b)=x\cdot y$. This works for every nondegenerate $B$. For $0\le 2t\le k$, let
$$
 Q(x)=\sum_{j=1}^t x_{2j-1}x_{2j},\qquad H=2^t,\qquad s=2^{k-2t}.
$$
Choose the two label sets $A,D$ by $Q(x)=0$ and $Q(y)=0$, respectively. For ordered pairs choose the first prime in $A$ and the second in $D$. With $\alpha=|A|/h$, $\beta=|D|/h$, and $\mu$ the mean of $(-1)^{B(a,b)}$ over $A\times D$, the finite identities are
$$
 \alpha=\beta=\frac{H+1}{2H},\qquad
 \mu=\frac{H+3}{s(H+1)^2},\qquad
 F=\frac{1+\mu}{2}.
$$
Indeed, on the first $2t$ coordinates the sum of $(-1)^{Q(x)+x\cdot y}$ over $x$ equals $H(-1)^{Q(y)}$, by multiplying the two-coordinate identities. Thus $m=H(H+1)/2$ vectors have $Q=0$. The signed row sum over these vectors is $(H^2\mathbf 1_{x=0}+H(-1)^{Q(x)})/2$. Its sum over allowed $x$ is $(H^2+Hm)/2$. The remaining coordinates multiply the normalized mean by $1/s$. Choosing $t=\lfloor k/2\rfloor$ retains at least a quarter of all candidate pairs, with $\mu$ of order $1/\sqrt h$. The full set has $\mu=1/h$. The Hadamard matrix of $(-1)^B$ has orthogonal rows of squared norm $h$, so $|\mu|\le1/\sqrt{h\alpha\beta}$. This proves that the order $1/\sqrt h$ is optimal among independent choices of fixed positive density.

For small seeds each label gives one prime coset of index $Jh$ modulo $M$, where $J$ is the index of the original coset. At fixed data the prime number theorem in arithmetic progressions gives the limiting fractions above. Under the Dirichlet GRH input, uniformly for $X<p\le2X$, the count in each label is
$$
 \frac{\operatorname{Li}(2X)-\operatorname{Li}(X)}{Jh}
 +O(\sqrt X\log^2(2MX)).
$$
For $X=d^{c_1+o(1)},Y=d^{c_2+o(1)}$, with fixed $c_1,c_2>0$, summing the label counts in both intervals gives $F+O(d^{-\min(c_1,c_2)/2+o(1)})$ as the passing fraction inside the rectangle. Here $Jh=d^{o(1)}$ and $\log(2M)\ll\log(2d)$. Removing repeated primes in overlapping intervals fits the error, by deleting at most one copy of each such prime. These are counts of ordered pairs. The two restrictions may differ. [Uniform rational prime estimate and conventions](32-many-split-prime-twists.md#prime-ranges-and-the-quadratic-large-sieve)

## The character-sum cost

For $f:V\to\mathbf R$ let $\widehat f(\xi)=h^{-1}\sum_x f(x)(-1)^{x\cdot\xi}$. Write $L_A=\sum|\widehat{\mathbf 1_A}|$ and define $L_D$ similarly in the dual coordinates. For any nonempty rectangle,
$$
 \alpha\beta h|\mu|
 =\left|\sum_{y\in D}\widehat{\mathbf 1_A}(y)\right|
 =\left|\sum_{x\in A}\widehat{\mathbf 1_D}(x)\right|\le\min(L_A,L_D).
$$
Fourier inversion at an allowed label gives both norms at least one. Hence the cost $K=L_A L_D/(\alpha\beta)$ of estimating the two normalized projections term by term satisfies
$$
 K\ge\max\{h|\mu|,\ \alpha\beta h^2\mu^2\}.
$$
For the construction above $L_A=L_D=(H+1)/2$, by the same two-coordinate identity, so $K=H^2$. At fixed positive density the cost is therefore of optimal order for this bias. Restricting only one label to a subspace of codimension $c$ realizes the first bound exactly, with $\mu=2^c/h$, $\alpha=2^{-c}$, $\beta=1$ and $K=2^c$. In particular the endpoint where all pairs pass is available at density $1/h$.

At a nonresonant coefficient index the separated GRH estimates of Note 29 give relative error $O(J^2 K\sqrt{Z/(XY)}\log^7(2MXYZ))$ for a fixed polynomial of length $Z$ with coefficients bounded by $d_4(n)/\sqrt n$. The single-curve and joint central lengths still contain the original conductor factors. The improvement is in which lower-tail estimate suffices. For example a lower bound holding on $1/2-o(h^{-1/2})$ of the quadratic rectangle overlaps its passing subset at growing rank. An estimate on all pairs does not automatically give that estimate inside the rectangle. [Fixed-polynomial estimate](29-split-prime-twists.md#a-two-prime-moment-at-a-fixed-coefficient-index) · [Exact enumeration through rank seven](../scripts/split_prime_rectangles.py)
