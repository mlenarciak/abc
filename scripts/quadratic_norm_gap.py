"""Integer checks for the primitive norm inequalities in Note 87."""
from collections import Counter
from math import gcd, isqrt

count = Counter()


def square_part(n):
    """Return max f with f*f | n by trial division on the small sample."""
    f = 1
    d = 2
    while d*d <= n:
        while n % (d*d) == 0:
            f *= d
            n //= d*d
        if n % d == 0:
            n //= d
        d += 1 if d == 2 else 2
    return f


def le_unit_square(lhs, rhs, trace):
    """Decide lhs <= rhs * (trace + sqrt(trace^2+1))^2 exactly."""
    assert rhs > 0 and trace > 0
    gap = lhs - (2*trace**2 + 1)*rhs
    return gap <= 0 or gap*gap <= 4*trace**2*(trace**2 + 1)*rhs**2


def check_norm(U, m, f, u, w, proper=False):
    assert gcd(u, w) == 1
    A = abs(u*u - m*w*w)
    assert A
    if proper:
        assert 1 < A and A*A <= 4*m
        count["proper convergents"] += 1
    if not 1 < A < m:
        return
    count["primitive norms"] += 1
    d = gcd(u, f)
    assert m % (d*d) == A % (d*d) == 0 and d*d < A
    if d > 1:
        count["nontrivial overlaps"] += 1
        if proper:
            count["proper overlaps"] += 1
    for n in range(1, 10):
        L = 2*n+1
        K = 2*n*(n+1)
        assert le_unit_square(m**L * d**(2*(K-L)), A**K, U)
        count["power inequalities"] += 1
    if proper:
        assert le_unit_square(d**194, 2**112 * m**41, U)
        count["index-seven cutoff"] += 1


def check_period(U, g, m, f):
    """Walk to the fundamental negative convergent U/g of sqrt(m)."""
    assert m*g*g == U*U + 1
    t = isqrt(m)
    P, Q, digit = 0, 1, t
    u0, u1, w0, w1 = 0, 1, 1, 0
    for index in range(8*U.bit_length()+10):
        u, w = digit*u1 + u0, digit*w1 + w0
        A = abs(u*u - m*w*w)
        P = digit*Q - P
        assert (m-P*P) % Q == 0
        Q = (m-P*P)//Q
        assert Q == A
        if A == 1:
            assert index % 2 == 0 and (u,w) == (U,g)
            count["fundamental periods"] += 1
            return
        assert 0 < w < g and u < U
        check_norm(U, m, f, u, w, True)
        u0, u1, w0, w1 = u1, u, w1, w
        digit = (t + P)//Q
    raise AssertionError((U,g,m))


def check_trace(U):
    f0 = square_part(U*U+1)
    count["supported traces"] += 1
    for g in range(1, f0+1):
        if f0 % g:
            continue
        m = (U*U+1)//(g*g)
        f = f0//g
        check_period(U, g, m, f)
        for w in range(1, 34):
            t = isqrt(m*w*w)
            for u in range(max(1, t-4), t+6):
                if gcd(u, w) == 1:
                    check_norm(U, m, f, u, w)


for a in range(7):
    for b in range(6):
        U = 13**a * 29**b
        if U <= 5000000:
            check_trace(U)

# The threshold on these deformations holds, but the trace is not a
# supported one. The period computation checks fundamentality directly.
for U, p, f in ((43,5,1), (3467168497,3229937,1), (2696082497854057,554284444201,5)):
    m = (U*U+1)//(p*p)
    assert square_part(m) == f and U**3 <= 13**3*p**4
    check_period(U,p,m,f)

# At U=7 the maximal-order generator is 1+sqrt(2). In the order of
# sqrt(50), (5+sqrt(50))^3 = 125*(7+sqrt(50)). This primitive pair
# has d=5 and normalized norm 1. The index-seven overlap bound fails.
assert (5**3 + 3*5*50, 3*5**2 + 50) == (125*7,125)
assert not le_unit_square(50**15 * 5**194, 25**112, 7)
for key in sorted(count):
    print(key, count[key])
assert count["proper overlaps"] > 0
print("Nonfundamental overlap counterexample verified")
