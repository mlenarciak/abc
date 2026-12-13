"""Exact congruence, period and height checks for the two exterior digits of a half-word."""
from collections import Counter
from itertools import product
from math import gcd, isqrt

from benchmark_pell_orientations import cf_period, digit_matrix


def check_half(a, middle, b):
    g, v, w, z = digit_matrix(middle)
    e = g*z - v*w
    n, c = a*g+w, b*g+v
    assert min(n, c) > g >= 1 and gcd(n, g) == gcd(c, g) == 1
    half = (a,) + middle + (b,)
    h, k, l, s = digit_matrix(half)
    assert (g*h, k, l, s) == (n*c+e, n, c, g)
    word = half + half[::-1]
    P, D, D2, S = digit_matrix(word)
    L = g*g*P
    assert D == D2 and P*S-D*D == 1
    assert (S, g*D, L) == (c*c+g*g, n*S+e*c, n*n*S+2*e*n*c+1)
    if P % 2 == 0:
        assert S*D % 2 == 1
        return e, 'incompatible'
    t = S*D*pow(2, -1, P) % P or P
    k = (S*D-2*t)//P
    assert S*D-2*t == k*P
    J = g*S-n*k
    assert L*J == 2*g*g*n*t + g*S*(e*n*c+1)
    assert L*(n*J-g*e*c) == 2*g*g*n*n*t + g*(n*(g*g-c*c)-e*c)
    last = n*(n*J-g*e*c)+g
    assert last and last % n == g
    assert L*last == 2*g*g*n**3*t + g*(2*n*n*g*g+e*n*c+1)
    assert (100*g*g*t)**2 >= P or P < 2_560_000*g**8
    U = t*P + D
    m, rem = divmod(U*U+1, P*P)
    assert rem == 0 and t*t < m < (t+1)**2
    digits = cf_period(m)
    proposed = list(word) + [2*t]
    assert len(proposed) % len(digits) == 0
    assert proposed == digits*(len(proposed)//len(digits))
    assert P < 1300**6*g**12 or U**3 > 13**3*P**4
    return e, 'size-qualified at relative cutoff' if U**3 <= 13**3*P**4 else 'ordinary'


def main():
    stats = Counter()
    middles = ((1,), (2,), (1, 1), (1, 2), (2, 1), (2, 3), (1, 1, 1),
               (3, 2, 1), (1, 2, 1, 2))
    for middle in middles:
        for a, b in product(range(1, 37), repeat=2):
            stats[check_half(a, middle, b)] += 1
    for e in (-1, 1):
        assert stats[e, 'ordinary'] and stats[e, 'size-qualified at relative cutoff']
    for (e, status), count in sorted(stats.items()):
        print(f"det {e:+d}, {status}: {count}")
    assert 10**(19*16)*1300**8 < 29**227
    half = (3, 1, 1, 38)
    m, t, P, U = 45065, 212, 72949, 15485992
    assert cf_period(m) == list(half+half[::-1]) + [2*t]
    assert U*U+1 == m*P*P and U**3 < 13**3*P**4 and U % 13
    assert all(P % q for q in range(2, isqrt(P)+1))
    # Without a middle word the repeated digit a=2t yields period one.
    a = 1000
    t = a//2
    P, D, _, S = digit_matrix((a,)*4)
    assert P*S-D*D == 1 and (S*D-2*t) % P == 0
    assert (t*P+D)**2 + 1 == (t*t+1)*P**2
    assert (100*t)**2 < P and P > 2_560_000 and cf_period(t*t+1) == [a]
    print("Empty-middle control and first benchmark threshold passed.")


if __name__ == '__main__':
    main()
