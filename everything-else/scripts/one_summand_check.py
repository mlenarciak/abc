"""Finite controls for Paper 18 on small radicals and large exponents.

We verify short-block products, row counts, signed corrections, rounding
losses on every side, and the weighted mesh inequality. Sampling triples
does not prove an asymptotic estimate.
"""
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt


def factors(x):
    answer = {}
    for p in range(2, isqrt(x)+1):
        while x % p == 0:
            answer[p] = answer.get(p, 0) + 1
            x //= p
    if x > 1:
        answer[x] = 1
    return answer


def floor(x):
    return x.numerator // x.denominator


def count_rows():
    count = 0
    for r, t, q, k in product(range(2, 15), (1, 3, 7), (7, 13, 31, 53), (2, 3, 7)):
        b = Fraction(k-1, k)
        D = t*r*q
        n0 = sum(comb(D-q*a-1+r, r) for a in range(t*r))
        J = ((k-1)*D-1) // k
        assert J < b*D <= J+1
        n1 = comb(J+r, r)
        assert n0 <= t*r*comb(D+r, r)
        assert Fraction(n0, n1) <= t*r*(Fraction(D+r, 1)/(b*D))**r
        if r <= 3 and t == 1 and q == 7:
            assert n0 == sum(q*a+sum(nu) < D for a in range(t*r)
                             for nu in product(range(D), repeat=r))
            assert n1 == sum(sum(nu) < b*D for nu in product(range(D), repeat=r))
        count += 1
    return count


def correction_checks():
    count = 0
    for c in range(3, 170):
        for a in range(1, c//2+1):
            if gcd(a, c) > 1:
                continue
            b = c-a
            for X, z in ((a, Fraction(b, c)), (b, Fraction(a, c)), (c, -Fraction(a, b))):
                ev = factors(abs(z.numerator))
                ev.update({p: -e for p, e in factors(z.denominator).items()})
                assert set(ev) == set(factors(a*b*c//X))
                facX = factors(X)
                for A in (1, 2, 3, 5, 11):
                    Q, rad = 1, 1
                    for p, e in facX.items():
                        Q *= p**(e//A)
                        rad *= p
                    assert (1-z).numerator % (Q**A) == 0
                    assert Q**A <= X < (Q*rad)**A or X == 1
                    for j in (1, 2, 3):
                        w = Fraction(1)
                        for p, e in ev.items():
                            f = floor(Fraction(j*e, A) + Fraction(1, 2))
                            assert abs(2*(A*f-j*e)) <= A
                            w *= Fraction(p)**f
                        assert gcd(Q, w.numerator*w.denominator) == 1
                        comp = w**A / abs(z)**j
                        for p, e in ev.items():
                            f = floor(Fraction(j*e, A) + Fraction(1, 2))
                            comp /= Fraction(p)**(A*f-j*e)
                        assert comp == 1
                        count += 1
    return count


def mesh_checks():
    count = 0
    for es in product(range(6), repeat=3):
        for ws in ((1, 1, 1), (3, 2, 1), (4, 1, 5)):
            for h in (Fraction(3, 4), Fraction(1), Fraction(7, 5)):
                s = sum(w*e for w, e in zip(ws, es))
                profiles = [sum(w for w, e in zip(ws, es) if (j+1)*h < e)
                            for j in range(10)]
                assert h*sum(profiles) <= s
                for k in range(1, 11):
                    P = min(profiles[j]+(j+1)*h for j in range(k))
                    assert h*(k*P - k*(k+1)*h/2) <= s
                    if k*h <= P <= (k+1)*h:
                        assert P*(P-h)/2 <= s
                    count += 1
    return count


def arc_block_checks():
    checks = 0
    for A in (101, 107, 223, 227, 503, 1009):
        for Y in range(1, 1+isqrt(A)):
            for n in range(3*A//4, A-Y+1, Y):
                primes = [p for p in range(n+1, n+Y+1) if factors(p) == {p: 1}]
                b = comb(n+Y, Y)
                for p in primes:
                    assert p > Y and b % p == 0
                    b //= p
                assert b >= 1
                checks += 1
    return checks


if __name__ == "__main__":
    print("short-interval prime controls", arc_block_checks())
    print("row counts", count_rows())
    print("weighted mesh cases", mesh_checks())
    print("signed rounding cases", correction_checks())
    print("PASS")
