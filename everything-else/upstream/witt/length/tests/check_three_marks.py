"""Recompute the three changes of coordinate and the harmonic constants exactly."""
from fractions import Fraction as Q
from math import comb


def reciprocal():
    count = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29):
        def div(a, b):
            return a*pow(b, -1, p) % p
        for u in range(1, p-1):
            # Matrix, inverse image of the base, expected shift factor.
            tags = [((1, 0, 0, 1), u, 1),
                    ((-1, -1, 0, 1), -1-u, div(u*u, (u+1)**2)),
                    ((-1, 0, 1, 1), div(-u, u+1), div(1, (u+1)**2))]
            for (a, b, c, d), v, factor in tags:
                assert div(a*v+b, c*v+d) == u
                alpha = div(v*(a*d-b*c), u*(c*v+d)**2)
                beta = div(c*v, c*v+d)
                assert div(1, alpha*alpha) == factor
                for X in range(p):
                    if (c*v*(1+X)+d) % p:
                        transformed = div(a*v*(1+X)+b, c*v*(1+X)+d)
                        assert div(transformed-u, u) == div(alpha*X, 1+beta*X)
                # F'=delta/(alpha*Y)+beta*delta/alpha where
                # Y=(1+delta/(e*alpha*J))^e-1. Compare through delta^2
                # by recursively inverting Y/delta, not its closed form.
                for e in (1, 2):
                    for J in range(1, p):
                        g = [div(comb(e, i+1), (e*alpha*J)**(i+1))
                             for i in range(3)]
                        w = [div(1, g[0])]
                        for i in (1, 2):
                            w.append(div(-sum(w[i-j]*g[j] for j in range(1, i+1)),
                                         g[0]))
                        coeffs = [div(x, alpha) for x in w]
                        coeffs[1] = (coeffs[1]+div(beta, alpha)) % p
                        assert coeffs[0] == J
                        assert coeffs[1] == div(beta-div(e-1, 2*e), alpha)
                        assert coeffs[2] == (div(factor, 16*J) if e == 2 else 0)
                        count += 1
    print("PASS reciprocal substitutions", count)


def constants():
    harmonic = [Q(0)]
    for i in range(1, 12):
        harmonic.append(harmonic[-1] + Q(1, i))
    for i in range(1, 5):
        assert 9*i <= 14*harmonic[2*i-1]
    assert 18*9-9 <= 98*(harmonic[7]-1)
    count = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        a = Q(6*p, p-1)
        C = 14+Q(6, p**3-1)+Q(2, p*p*(p-1))
        assert a <= 9 and C <= 14+Q(40, 117)
        assert Q(25*a-9, 7) <= a + 14*(harmonic[7]-1)
        for t in (Q(0), Q(1), Q(3)):
            # Vertices of the normalized starting bound with d0=t.
            D = [t, a-Q(p+1, p-1)*t]
            T = sum(D)
            assert T <= a
            for n in range(2, 30):
                D.append((D[-1]+n*D[-2])/(n-1))
                assert D[n] == D[n % 2] + (n//2)*T
                if n % 2:
                    assert sum(D) == (n//2+1)**2*T
            for n in range(1, 10):
                assert D[n] <= a+14*harmonic[n-1]
        for r in range(1, 10001):
            q = r
            floors = 0
            while q:
                floors += q
                q //= p**3
            k = r // p**3
            # m=(d_n-3 Delta)/2 gives D0=3 Delta, D1=4 Delta.
            lhs = 8*r+6*floors+Q(2*p*k, p-1)
            assert lhs <= C*r
            if r < p**3:
                assert lhs == 14*r
            count += 1
    print("PASS harmonic and floor bounds", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    reciprocal()
    constants()
