"""Exact lower bound for the limiting three-system Witt count.

Integrands are monotone on every interval used here. Every rounding
operation in the certificate is outward and uses integer arithmetic.
No numerical or special-function library is required.
"""
from functools import lru_cache

N = 20000
A, B, C = 536*N//1000, 636*N//1000, 273*N//100
T, LAST = 8*N, 80
Q, K = 1 << 100, 34
H = 1 << K


def ceil_ratio(x, y):
    return (x + y - 1) // y


def decay(lo, hi):
    # Input and output have denominator Q.
    # (1 - hi/(Q*H))^H <= exp(-z) <= (1 + lo/(Q*H))^(-H).
    assert 0 <= lo <= hi <= H*Q
    left = Q - ceil_ratio(hi, H)
    right = ceil_ratio(H*Q*Q, H*Q + lo)
    for _ in range(K):
        left = left*left//Q
        right = ceil_ratio(right*right, Q)
    assert 0 <= left <= right <= Q
    return left, right


@lru_cache(maxsize=None)
def F(j):
    u = 2*j+C
    low, high = decay(abs(u)*Q//N, ceil_ratio(abs(u)*Q, N))
    if u < 0:
        low, high = Q*Q//high, ceil_ratio(Q*Q, low)
    return decay(low, high)


def main():
    # I - 3*C1 = 2 integral_0^a K - integral_a^infty K.
    # The kernel K(t) = F(t)F(-t) decreases for t >= 0.
    credit = 2*sum(F(j)[0]*F(-j)[0] for j in range(1, A+1))
    first = sum(F(j)[1]*F(-j)[1] for j in range(A, T))
    # C_e has increasing integrand on (-infty, a]. Capping F inputs
    # at t = 8 only increases our upper bound on the total cost.
    lower = [F(j)[0] for j in range(T+1)]
    higher = 0
    for j in range(-T+1, A+1):
        total = 0
        for e in range(2, LAST+1):
            target = e*(B-j)-B
            if target >= T:
                total += (LAST+1-e)*(Q-lower[T])
                break
            total += Q-(lower[target] if target >= 0 else F(target)[0])
        higher += F(j)[1]*total
    net = credit-first-3*higher
    den = Q*Q*N
    print('Net before tail subtraction, lower bound in millionths', net*10**6//den)
    # Combined omitted tails are less than 10^-5.
    assert 10**6*net > 260*den
    print('Certified limiting surplus > 1/4000')


if __name__ == '__main__':
    main()
