"""Replay Note 53 with integer arithmetic and ordinary continued fractions."""
from math import isqrt

from benchmark_pell_periods import convergent


def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def cf_period(m):
    t = isqrt(m)
    P, Q, digit = 0, 1, t
    digits = []
    while True:
        P = digit*Q - P
        Q = (m - P*P) // Q
        digit = (t + P) // Q
        digits.append(digit)
        if digit == 2*t:
            return digits


def midpoint(m, digits):
    h, prev_h, q, prev_q = 1, 0, 0, 1
    k = len(digits) // 2
    for a in [isqrt(m)] + digits[:k]:
        h, prev_h = a*h + prev_h, h
        q, prev_q = a*q + prev_q, q
    pi = q, (-1)**(k-1)*prev_q
    alpha_pi = h, (-1)**k*prev_h
    U, imag = mul(pi, alpha_pi)
    assert imag == 1
    p = sum(a*a for a in pi)
    num = mul(alpha_pi, (pi[0], -pi[1]))
    assert all(a % p == 0 for a in num)
    alpha = num[0] // p, num[1] // p
    assert U*U + 1 == m*p*p
    return pi, alpha, U, p


def check_row(m, digits):
    pi, alpha, U, p = midpoint(m, digits)
    h, c = mul(alpha, pi)
    r, s = pi
    beta = h, -c
    assert r*beta[1] - s*beta[0] == -1
    assert U % 5 in (2, 3)
    X, Y = 1, 0
    for k in range(4):
        w = tuple(a*X + b*Y for a, b in zip(pi, beta))
        R, I = mul(alpha, mul(w, w))
        assert I == (-1)**k and R == U*(X*X + m*Y*Y) + 2*m*p*X*Y
        n = sum(a*a for a in w)
        assert n == p*(X*X + m*Y*Y) + 2*U*X*Y
        if k == 1:
            assert n == p*(4*U*U + 1)
        X, Y = U*X + m*p*Y, p*X + U*Y

    count = 0
    for a in range(-isqrt(m), isqrt(m) + 1):
        b = isqrt(m - a*a)
        if b*b + a*a != m:
            continue
        for c in {b, -b}:
            gamma = a, c
            divides = any(all(t % m == 0 for t in mul((T, 1), (a, -c)))
                          for T in (U, -U))
            actual = any(mul(gamma, mul(w, w))[1] == 1
                         for w in [pi, (r, -s), (-s, r), (s, r)])
            orientation = abs(a), abs(c)
            expected = abs(alpha[0]), abs(alpha[1])
            assert divides == (orientation in (expected, expected[::-1]))
            assert actual == (orientation == expected)
            count += 1
    for a in range(-5, 6):
        for b in range(6):
            n = a*a + b*b
            if 0 < n < p:
                power_two = n & -n
                A, B = a*r + b*s, b*r - a*s
                bound = p*(3*power_two*p - n)
                assert 2*U*abs(A*B) >= bound and U*abs(A*A - B*B) >= bound
    return count


def check_repeated_periods():
    assert cf_period(58) == [1, 1, 1, 1, 1, 1, 14]
    assert convergent([7] + [1]*6) == (99, 13)
    count = 0
    for m in range(2, 2001):
        t = isqrt(m)
        if m == t*t:
            continue
        digits = cf_period(m)
        if len(digits) < 3 or len(digits) % 2 == 0:
            continue
        word = digits[:-1]
        p, D = convergent(word)
        D2, C = convergent(word[:-1])
        assert D == D2 and p*C-D*D == 1
        for length in range(1, len(word)//2 + 1):
            repeats, remainder = divmod(len(word), length)
            block = word[:length]
            if remainder or block*repeats != word:
                continue
            u, v = convergent(block)
            v2, w = convergent(block[:-1])
            assert v == v2 and 1 <= v <= u and 0 <= w <= u
            assert (u-w)*D == v*(p-C) and 2*t*D+C == p*(m-t*t)
            multiplier = 2*t*v-u+w
            assert multiplier != 0 and multiplier % p == 0
            assert p**(repeats-1) <= (2*t+1)**repeats and p < 9*m
            count += 1
    assert count == 44
    print(f"Repeated-block bound passed for {count} decompositions at m through 2000.")


def digit_matrix(word):
    if not word:
        return 1, 0, 0, 1
    u, w = convergent(word)
    v, z = convergent(word[:-1])
    return u, v, w, z


def check_mirrored_blocks():
    assert cf_period(1898) == [1, 1, 3, 3, 1, 1, 86]
    assert convergent([43, 1, 1, 3, 3, 1, 1]) == (2309, 53)
    cases = empty = odd = 0
    for m in range(10, 2001):
        t = isqrt(m)
        if m == t*t:
            continue
        digits = cf_period(m)
        if len(digits) % 2 == 0:
            continue
        word = digits[:-1]
        p, D, D2, C = digit_matrix(word)
        assert D == D2 and p*C-D*D == 1
        for length in range(1, len(word)//2 + 1):
            block = word[:length]
            u, v, w, z = digit_matrix(block)
            for h in range(1, len(word)//(2*length) + 1):
                n = h*length
                if word[:n] != block*h:
                    break
                core = word[n:-n]
                assert core == core[::-1] and word[-n:] == word[:n][::-1]
                P0, D0, D02, C0 = digit_matrix(core)
                assert D0 == D02
                E = (u-z)*D+v*C-w*p
                assert E == (u*z-v*w)**h * ((u-z)*D0+v*C0-w*P0)
                L0 = 2*t*v-u+z
                assert L0 > 0 and L0*D+E == p*(v*(m-t*t)-w)
                norm = L0*L0+E*E
                assert norm % p == 0 and p <= norm <= u*u*((2*t+1)**2+4*P0*P0)
                if (m, length, h) == (1898, 1, 2):
                    assert (p, L0, E, norm//p) == (53, 85, -6, 137)
                cases += 1
                empty += not core
                odd += length % 2
    assert (cases, empty) == (2269, 265) and odd > 0
    print(f"Mirrored-block norm checked for {cases} decompositions, including {empty} empty cores.")


def main():
    modulus = 137**2
    g = pow(29, 256, modulus)
    assert pow(g, 2329, modulus) == 1 and 2329 == 17*137
    assert all(pow(g, 2329 // q, modulus) != 1 for q in (17, 137))
    z = 13*pow(29, 227 + 256*2299, modulus) % modulus
    assert z == 12156 and (z*z + 1) % modulus == 0 and z % 137 == 100
    numerator, denominator = 1, 0
    for a in reversed([1, 2, 1, 2, 2, 1, 2, 1]):
        numerator, denominator = a*numerator + denominator, numerator
    assert (numerator, denominator) == (137, 100)

    checks = 0
    for m in range(10, 10000, 40):
        digits = cf_period(m)
        if len(digits) >= 3 and len(digits) % 2:
            checks += check_row(m, digits)
    assert checks == 1496
    print(f"Period-nine control and {checks} Gaussian orientation checks passed.")
    check_repeated_periods()
    check_mirrored_blocks()


if __name__ == "__main__":
    main()
