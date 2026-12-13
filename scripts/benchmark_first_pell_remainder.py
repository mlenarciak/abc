"""Exact conjugate checks for the first complete-quotient denominator."""
from math import isqrt


def multiply(left, right, m):
    a, b = left
    c, d = right
    return a*c + m*b*d, a*d + b*c


def power(value, exponent, m):
    result = (1, 0)
    while exponent:
        if exponent % 2:
            result = multiply(result, value, m)
        value = multiply(value, value, m)
        exponent //= 2
    return result


def positive(value, m):
    a, b = value
    if b < 0:
        return a > 0 and a*a > m*b*b
    if a >= 0:
        return a > 0 or b > 0
    return m*b*b > a*a


def nearest_power(m, U, p, a=None, q=1):
    if a is None:
        a = isqrt(m)
    d = abs(a*a - m*q*q)
    assert U*U + 1 == m*p*p and d > 0
    # n is the first integer with e^4 <= gamma^(4n+2).
    # Multiplication by d^(2n+1) clears the square-root denominator.
    e4 = power((U, p), 4, m)
    n = 0
    while True:
        j = 2*n + 1
        rhs = power((a, q), 2*j, m)
        diff = tuple(a*d**j - b for a, b in zip(e4, rhs))
        if not positive(diff, m):
            return n, multiply((U, p), power((a, -q), n, m), m)
        n += 1


def fundamental_negative_solution(m):
    """First negative Pell convergent, or None after an even period."""
    t = isqrt(m)
    offset, denominator, digit = 0, 1, t
    u0, u1, q0, q1 = 0, 1, 1, 0
    while True:
        u0, u1 = u1, digit*u1 + u0
        q0, q1 = q1, digit*q1 + q0
        if u1*u1 - m*q1*q1 == -1:
            return u1, q1
        offset = denominator*digit - offset
        denominator = (m-offset*offset)//denominator
        digit = (t+offset)//denominator
        if denominator == 1:
            return None


def verify(m, U, p):
    n, A = nearest_power(m, U, p)
    d = m-isqrt(m)**2
    assert n >= 1 and A[1] != 0 and m < 4*d**(2*n-1)
    return n, A


def verify_approximation(m, U, p, a, q):
    # K>1 is exactly m > a+q√m.
    assert positive((m-a, -q), m)
    d = abs(a*a-m*q*q)
    n, A = nearest_power(m, U, p, a, q)
    assert n >= 1 and A[1] != 0
    # Compare d^(2n-1) (a+q√m)^2 with m² exactly.
    real, radical = power((a, q), 2, m)
    multiplier = d**(2*n-1)
    assert not positive((m*m-real*multiplier, -radical*multiplier), m)


def main():
    for b, p in ((3, 5), (8, 5), (24, 17)):
        U = 13*29**b
        m, remainder = divmod(U*U+1, p*p)
        assert not remainder
        result = verify(m, U, p)
        for q in range(1, p):
            below = isqrt(m*q*q)
            for a in (below, below+1):
                verify_approximation(m, U, p, a, q)
        if b == 3:
            assert result == (2, (38047, 1))

    # For squarefree m=2 mod 4 the usual integer Pell order is maximal.
    count = 0
    for m in range(6, 1000, 4):
        if any(m % (q*q) == 0 for q in range(2, isqrt(m)+1)):
            continue
        solution = fundamental_negative_solution(m)
        if solution and solution[1] >= 2:
            verify(m, *solution)
            if m > 9:
                verify_approximation(m, *solution, isqrt(m)+1, 1)
            count += 1
    assert count > 10

    assert nearest_power(5, 38, 17) == (3, (-1, 0))
    # Proper power (4+√17)^3, and its root with p=1, on the upper side.
    verify_approximation(17, 268, 65, 5, 1)
    verify_approximation(17, 4, 1, 5, 1)
    print(f"First Pell remainder checks passed for {count} maximal-order examples,"
          " three supported square divisors, and the proper-power counterexample.")


if __name__ == "__main__":
    main()
