"""Exact diagonal jets of genuinely algebraic cubic transports.

Use P=1+X+Y+Z, A=X+Y+Z, M=XYZ.  If R^3=P the roots are
M(R+A R^2), taken over all three determinations of R.  Their
power matrix is V(R) B(A,P) diag(1,M,M²), where V(R) has rows
(1,R,R²) and B is written below.  Vary a slow variable as Z=z+t.
Then V(R0)^{-1} V(R)=diag(1,L,L²) with L=(P/P0)^(1/3), and
the normalized transport J is uniquely specified by
    B0 J = diag(1,L,L²) B diag(1,M/M0,(M/M0)^2).
The actual transport entry (i,j) is M0^(j-i) J_ij.
The formulas check two stages, genuine Laurent poles, the
rational common denominators and permutation of all root labels.
All coefficient operations are exact in Q[X,Y,t]/(X^a,Y^b,t^c).
"""

from fractions import Fraction as F
from itertools import permutations
from math import lcm

O = (0, 0, 0)
X = {(1, 0, 0): F(1)}
Y = {(0, 1, 0): F(1)}
T = {(0, 0, 1): F(1)}
I = {O: F(1)}
CAP = (4, 3, 5)


def c(v):
    return {O: F(v)} if v else {}


def plus(*polys):
    out = {}
    for p in polys:
        for a, v in p.items():
            out[a] = out.get(a, 0) + v
    return {a: v for a, v in out.items() if v}


def mul(*polys):
    out = I
    for p in polys:
        temp = {}
        for (i, j, k), v in out.items():
            for (l, m, n), w in p.items():
                if i + l > CAP[0] or j + m > CAP[1] or k + n > CAP[2]:
                    continue
                a = (i + l, j + m, k + n)
                temp[a] = temp.get(a, 0) + v * w
        out = {a: v for a, v in temp.items() if v}
    return out


def inv(p):
    z = p[O]
    q = mul(c(-1 / z), plus(p, c(-z)))
    out = c(1 / z)
    prev = out
    for _ in range(sum(CAP)):
        prev = mul(prev, q)
        out = plus(out, prev)
    assert mul(out, p) == I
    return out


def cubic_unit(u):
    # Newton lifting, with an independent binomial check.
    assert O not in u
    target = plus(I, u)
    g = I
    for _ in range(CAP[-1].bit_length()):
        g = mul(c(F(1, 3)), plus(mul(c(2), g), mul(target, inv(mul(g, g)))))
    assert mul(g, g, g) == target
    coef, prev, check = F(1), I, I
    for j in range(1, CAP[-1] + 1):
        coef *= (F(1, 3) - j + 1) / j
        prev = mul(prev, u)
        check = plus(check, mul(c(coef), prev))
    assert check == g
    return g


def matrix_product(A, B):
    return [
        [plus(*(mul(x, y) for x, y in zip(row, col))) for col in zip(*B)] for row in A
    ]


def B(A, P):
    return [[I, {}, mul(c(2), A, P)], [{}, I, mul(A, A, P)], [{}, A, I]]


def test(z, y=None):
    # y=None leaves Y as the second faster indeterminate.
    # Otherwise Z denotes the next block and Y is now fixed.
    y0 = F(0) if y is None else y
    A0 = plus(X, c(z), Y if y is None else c(y))
    P0 = plus(I, A0)
    A, P = plus(A0, T), plus(P0, T)
    L = cubic_unit(mul(T, inv(P0)))
    ratio = plus(I, mul(T, c(1 / z)))
    left = B(A0, P0)
    rhs = B(A, P)
    rpow, lpow = [I, ratio, mul(ratio, ratio)], [I, L, mul(L, L)]
    rhs = [[mul(lpow[i], rhs[i][j], rpow[j]) for j in range(3)] for i in range(3)]
    den = plus(I, mul(c(-1), A0, A0, A0, P0))
    iden = inv(den)
    J = [[{} for j in range(3)] for i in range(3)]
    for j in range(3):
        J[2][j] = mul(iden, plus(rhs[2][j], mul(c(-1), A0, rhs[1][j])))
        J[1][j] = plus(rhs[1][j], mul(c(-1), left[1][2], J[2][j]))
        J[0][j] = plus(rhs[0][j], mul(c(-1), left[0][2], J[2][j]))
    assert matrix_product(left, J) == rhs
    # Row actions are checked on both multiplication matrices.
    for perm in permutations(range(3)):
        assert matrix_product([left[i] for i in perm], J) == [rhs[i] for i in perm]
    p = lcm(z.denominator, y0.denominator)
    u = int((z + y0) * p)
    Pn = p + u
    Dn = p**4 - u**3 * Pn
    assert Dn and Pn
    M0 = z if y is None else z * y
    checks = 0
    poles = 0
    for i, row in enumerate(J):
        for j, elt in enumerate(row):
            assert {a: w for a, w in elt.items() if a[2] == 0} == (I if i == j else {})
            for (a, b, r), w in elt.items():
                value = M0 ** (j - i) * w
                # P0^(-r) contributes Pn^(r+a+b).
                # Inverting p^4*(1-A0^3 P0) contributes Dn^(1+a+b).
                bound = (
                    (p * z.numerator * M0.numerator) ** 10
                    * 3 ** (2 * r)
                    * Pn ** (r + a + b)
                    * Dn ** (1 + a + b)
                )
                assert (bound * value).denominator == 1
                checks += 1
                if a + j - i < 0 or (y is None and b + j - i < 0):
                    poles += 1
    assert poles > 0
    print(f"z={z}, y={y}, exact coefficients {checks}, Laurent poles {poles}")


if __name__ == "__main__":
    for q in (F(3), F(5, 2)):
        test(1 / q)
        test(1 / q**3, 1 / q)
    print("PASS")
