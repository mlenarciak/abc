#!/usr/bin/env python3
"""Check the projected normalizer and recovery of a masked central translate."""
from math import factorial
from random import Random
from check_words import axis_image, matrix_mul, center, b


def check(rng, s, p):
    modulus = p**s
    one = [[int(i == j) for j in range(s+1)] for i in range(s+1)]

    def matrix():
        return [[rng.randrange(modulus) if i < j else one[i][j]
                 for j in range(s+1)] for i in range(s+1)]

    def mul(g, h):
        return [[z % modulus for z in row] for row in matrix_mul(g, h)]

    def inverse(g):
        h = [row[:] for row in one]
        for j in range(1, s+1):
            for i in reversed(range(j)):
                h[i][j] = -sum(g[i][k]*h[k][j] for k in range(i+1, j+1)) % modulus
        assert mul(h, g) == one == mul(g, h)
        return h

    def teich(x):
        return pow(x, p**(s-1), modulus)

    def cut(x, k):
        a = 0
        for i in range(k):
            a = (a + p**i*teich((x-a)//p**i)) % modulus
        assert (a-x) % p**k == 0
        return a

    def normal(g):
        n = [row[:] for row in one]
        h = [row[:] for row in one]
        for width in range(1, s+1):
            for i in range(s+1-width):
                j = i + width
                z = (g[i][j] - sum(n[i][k]*h[k][j] for k in range(i+1,j))) % modulus
                n[i][j] = cut(z, width)
                h[i][j] = (z - n[i][j]) % modulus
        assert mul(n, h) == g
        return n

    def pascal(x):
        return mul(one, axis_image(b(s, x), 1))

    def fill(block, column):
        result = [row[:] for row in block]
        for i in range(s):
            result[i][s] = column[i]
        return result

    def read(g):
        return g[s-2][s-1] % p, [g[i][s] for i in range(s)]

    def section(x):
        return fill(pascal(teich(x[0])), x[1])

    def complete(g, x):
        t = teich(x[0] - read(g)[0])
        return fill(mul(g, pascal(t)), x[1])

    y = rng.randrange(modulus)
    n = normal(matrix())
    assert normal(n) == n
    x = read(n)
    assert read(normal(section(x))) == x
    g = matrix()
    central = [row[:] for row in one]
    central[0][s] = y
    translated = mul(mul(g, central), section(x))
    u = normal(translated)
    c = complete(g, read(u))
    assert normal(c) == u
    recovered = normal(mul(inverse(g), c))
    assert recovered[0][s] == (x[1][0] + y) % modulus
    if p >= s:
        d = pow(factorial(s-1), -1, modulus)
        assert mul(one, axis_image(center(s, y), d)) == central


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = Random(48950312)
    total = 0
    for s in range(2, 11):
        for p in (2, 3, 5, 7, 11):
            for i in range(6):
                check(rng, s, p)
                total += 1
    print("PASS", total, "projected cells, completions and center readers over Z/(p^s)")


if __name__ == "__main__":
    main()
