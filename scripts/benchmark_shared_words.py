"""Exact bounds for common forward/backward words of reduced quadratic states."""
from itertools import combinations
from math import isqrt

from benchmark_pell_orientations import cf_period, digit_matrix


def reduced_states(m):
    t = isqrt(m)
    states = {}
    for p in range(1, t+1):
        for q in range(1, t+p+1):
            if (m-p*p) % q or (q+p)**2 <= m:
                continue
            digit = (t+p)//q
            new_p = digit*q-p
            states[p, q] = (digit, (new_p, (m-new_p*new_p)//q))
    assert {successor for _, successor in states.values()} == states.keys()
    return states


def common_word(i, j, transitions):
    k, prev = 1, 0
    count = 0
    while transitions[i][0] == transitions[j][0]:
        digit, i = transitions[i]
        _, j = transitions[j]
        k, prev = digit*k+prev, k
        count += 1
        assert count <= len(transitions)**2
    return k, prev


def check_state_pairs(m):
    states = reduced_states(m)
    backward = {successor: (digit, source) for source, (digit, successor) in states.items()}
    count = shared = two_sided = 0
    t = isqrt(m)
    for i, j in combinations(states, 2):
        p, q = i
        s, v = j
        i_norm = 2*m-2*p*s-v*((m-p*p)//q)-q*((m-s*s)//v)
        assert i_norm and q*v*i_norm == (p*v-s*q)**2-m*(v-q)**2
        k, u = common_word(i, j, states)
        l, w = common_word(i, j, backward)
        lhs = abs(i_norm)*k*(k+u)*l*(l+w)
        # Exact comparison against (sqrt(m)+p)(sqrt(m)+s).
        residual = lhs - m - p*s
        assert residual <= 0 or residual**2 < (p+s)**2*m
        assert k <= t or (k-t)**2 < m
        count += 1
        shared += u > 0
        two_sided += bool(u and w)
    return count, shared, two_sided


def main():
    totals = [0, 0, 0]
    for m in range(2, 601):
        if isqrt(m)**2 != m:
            totals = [x+y for x, y in zip(totals, check_state_pairs(m))]
    assert all(totals)
    print(f"Radicands through 600: {totals[0]} distinct state pairs, "
          f"{totals[1]} common forward words, {totals[2]} nonempty in both directions.")
    for a in range(3, 26, 2):
        t = (a+1)**2//2
        m = t*t+a+2
        digits = cf_period(m)
        assert len(digits) >= 4 and digits[:2] == digits[-3:-1] == [a, a]
        assert digit_matrix((a, a))[0] == a*a+1
        if a == 11:
            assert m == 5197 and len(digits) == 17
    m = 197405
    t = isqrt(m)
    digits = cf_period(m)
    assert digits == [3,3,3,4,6,6,4,3,3,3,888]
    p, d, d2, c = digit_matrix(digits[:-1])
    U = t*p+d
    M, E = 2*t-3, 3*d+c-p
    assert (p,d,d2,c) == (803389,243286,243286,73673)
    assert all(p % q for q in range(2, isqrt(p)+1))
    assert (U,M,E) == (356948002,885,142) and M*M+E*E == p
    assert U*U+1 == m*p*p and 13**3*p**4 > U**3 and U%13
    assert 4*E*E < p and 16*U*U > p**3
    assert 16*169*1601**5 < 29**56 and 10*80**5 < 29**17
    print("Sharp coefficient family and Gaussian quintic control passed.")


if __name__ == '__main__':
    main()
