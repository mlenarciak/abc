"""An exact size-qualified model and an original benchmark row with the same return lattice."""

from bisect import bisect_right
from functools import cache
from math import gcd, isqrt, prod


def is_prime(value):
    if value < 2 or value % 2 == 0:
        return value == 2
    return all(value % divisor for divisor in range(3, isqrt(value) + 1, 2))


def row_trace(index, modulus):
    return 13 * pow(29, 227 + 256 * index, modulus) % modulus


def fourth_powers(trace, modulus):
    ratio = (trace + 1) * pow(trace - 1, -1, modulus) % modulus
    return pow(trace, 4, modulus), pow(ratio, 4, modulus)


def lift_row_indices(trace, prime, order, first, precision):
    indices = [first]
    stride = order
    modulus = prime
    for level in range(1, precision):
        next_modulus = modulus * prime
        current = row_trace(indices[-1], next_modulus)
        multiplier = pow(29, 256 * stride, next_modulus)
        residual = trace * pow(current, -1, next_modulus) % next_modulus
        assert residual % modulus == multiplier % modulus == 1
        digit = (residual - 1) // modulus * pow((multiplier - 1) // modulus, -1, prime) % prime
        indices.append(indices[-1] + stride * digit)
        stride *= prime
        modulus = next_modulus
        assert 0 <= indices[-1] < stride and row_trace(indices[-1], modulus) == trace % modulus
    return indices


def principal_discrete_log(first, second, prime, precision):
    """Solve first**slope = second in the units congruent to 1 modulo prime squared."""
    assert first % prime**2 == second % prime**2 == 1
    assert first % prime**3 != 1
    slope = 0
    place = 1
    modulus = prime**2
    for level in range(2, precision):
        next_modulus = modulus * prime
        residual = second * pow(first, -slope, next_modulus) % next_modulus
        multiplier = pow(first, place, next_modulus)
        assert residual % modulus == multiplier % modulus == 1
        digit = (residual - 1) // modulus * pow((multiplier - 1) // modulus, -1, prime) % prime
        slope += digit * place
        place *= prime
        modulus = next_modulus
    assert pow(first, slope, modulus) == second % modulus
    assert pow(first, place, modulus) == 1 and pow(first, place // prime, modulus) != 1
    return slope


def squared_length(vector):
    return vector[0]**2 + vector[1]**2


def reduced_basis(slope, index):
    shortest, other = (index, 0), (-slope, 1)
    while True:
        if squared_length(other) < squared_length(shortest):
            shortest, other = other, shortest
        dot = shortest[0] * other[0] + shortest[1] * other[1]
        norm = squared_length(shortest)
        if 2 * abs(dot) <= norm:
            break
        nearest = (2 * dot + norm) // (2 * norm)
        other = other[0] - nearest * shortest[0], other[1] - nearest * shortest[1]
    assert abs(shortest[0] * other[1] - shortest[1] * other[0]) == index
    assert all((x + slope * y) % index == 0 for x, y in (shortest, other))
    assert 2 * abs(dot) <= squared_length(shortest) <= squared_length(other)
    return shortest, other


def paired_benchmark_control():
    prime, base, cofactor = 338_573, 15_597_293, 179_329
    assert all(is_prime(number) for number in (13, 29, prime, base, 389, 461))
    trace = 13 * base
    assert cofactor == 389 * 461 and 0 < cofactor < prime and cofactor % 5 == 4
    assert trace**2 + 1 == 2 * cofactor * prime**2
    assert base**3 == 3_794_440_016_363_496_712_757 < prime**4 == 13_140_421_217_996_618_916_241
    assert (13**2 + 1) % prime != 0  # In the modified family, exponent 1 is the first ordinary hit.

    order, first = 84_643, 67_433
    factors = (13, 17, 383)
    assert all(is_prime(factor) for factor in factors) and order == 13 * 17 * 383
    step = pow(29, 256, prime)
    assert pow(step, order, prime) == 1 and all(pow(step, order // factor, prime) != 1 for factor in factors)
    assert pow(29, 256 * order, prime**2) == 1 + 284_959 * prime
    assert order % 2 and 0 <= first < order and row_trace(first, prime) == trace % prime
    assert (row_trace(first, prime**2)**2 + 1) % prime**2 != 0
    indices = lift_row_indices(trace, prime, order, first, 14)
    assert indices[1] == 6_774_469_938
    assert indices[-1] == 26658988738229330628979143957579516433296649092629529736587914300277498611195

    precision = 14
    modulus = prime**precision
    benchmark_trace = row_trace(indices[-1], modulus)
    assert benchmark_trace == trace
    assert fixed_residue(benchmark_trace, prime, precision) == cofactor
    assert row_trace(indices[-1], 5) == 2 and (row_trace(indices[-1], 5)**2 + 1) % 5 == 0
    assert prime < 29**4 and 16 < 3 * 227  # Every original row misses this prime's size cutoff.
    first_unit, second_unit = fourth_powers(trace, modulus)
    assert (first_unit, second_unit) == fourth_powers(benchmark_trace, modulus)
    slope = principal_discrete_log(first_unit, second_unit, prime, precision)
    index = prime**(precision - 2)
    shortest, other = reduced_basis(slope, index)
    assert shortest == (-681237809485909676991192569483497, -1391645587808924849362660522230438)
    norm = squared_length(shortest)
    assert norm == 2400762395141208532001595659456332510494046798125419043091729020853
    assert 1000 * norm > 1058 * index
    for r, t in (shortest, other):
        assert pow(first_unit, r, modulus) * pow(second_unit, t, modulus) % modulus == 1
    return indices[-1], slope, shortest, other, norm


def fixed_residue(trace, prime, precision):
    modulus = prime**precision
    half_norm = (trace**2 + 1) * pow(2, -1, modulus) % modulus
    assert half_norm % prime**2 == 0
    return half_norm // prime**2


# Complete factorizations of n-1 for the Lucas primality certificates.
PREDECESSORS = {
    9273413118746149: (2, 2, 3, 83, 1025111, 9082583),
    9082583: (2, 4541291),
    4541291: (2, 5, 13, 181, 193),
    1025111: (2, 5, 23, 4457),
    20976502479253: (2, 2, 3, 23, 67, 57427, 19753),
    4053121: (2, 2, 2, 2, 2, 2, 2, 3, 5, 2111),
    2438540539: (2, 3, 7, 31, 1872919),
    1872919: (2, 3, 3, 67, 1553),
    32044069155211: (2, 3, 5, 7, 47, 59, 55027337),
    55027337: (2, 2, 2, 7, 13, 131, 577),
    29262486469: (2, 2, 3, 2438540539),
    918949: (2, 2, 3, 76579),
    257077708583959: (2, 3, 3, 96661, 147754471),
    147754471: (2, 3, 5, 1609, 3061),
    91861817837: (2, 2, 67, 373, 918949),
    51341753: (2, 2, 2, 7, 11, 11, 7577),
    1867281825159239: (2, 107, 9311, 937129847),
    937129847: (2, 468564923),
    468564923: (2, 7, 103, 324941),
    324941: (2, 2, 5, 7, 11, 211),
    97698010064560623884711: (2, 5, 41, 49853, 4779809227644427),
    4779809227644427: (2, 3, 3, 3, 3, 3, 3, 3, 2332249, 468551),
    468551: (2, 5, 5, 9371),
    2332249: (2, 2, 2, 3, 97177),
    3443267685593636717: (2, 2, 461, 1867281825159239),
}


@cache
def certified_prime(number):
    if number < 100_000:
        return is_prime(number)
    factors = PREDECESSORS[number]
    assert prod(factors) == number - 1 and all(certified_prime(q) for q in factors)
    for q in set(factors):
        assert any(pow(a, number - 1, number) == 1 and
                   gcd(pow(a, (number - 1) // q, number) - 1, number) == 1 for a in range(2, 101))
    return True


def matching_case(prime, base, cofactor_factors, p_sign, five_sign, order_factors, first, norm_floor):
    assert all(certified_prime(number) for number in (prime, base, *cofactor_factors, *order_factors))
    trace = 13 * base
    cofactor = prod(cofactor_factors)
    assert 0 < cofactor < prime and 5 in cofactor_factors
    assert trace**2 + 1 == 2 * cofactor * prime**2 and base**3 < prime**4
    assert 170 % prime != 0  # The modified base hits first at exponent one.
    assert prime**4 < 29**(3 * 227)
    order = prod(order_factors)
    step = pow(29, 256, prime)
    assert pow(step, order, prime) == 1 and all(pow(step, order // q, prime) != 1 for q in order_factors)
    assert gcd(order, 10) == 1 and pow(29, 256 * order, prime**2) != 1
    assert 0 <= first < order and row_trace(first, prime) == p_sign * trace % prime
    assert (row_trace(first, prime**2)**2 + 1) % prime**2 != 0
    assert row_trace(0, 5) == five_sign * trace % 5 and pow(29, 256, 25) == 21

    # At p the trace is fixed through p^14. At 5 the two actual cofactors agree through 5^4.
    p_indices = lift_row_indices(p_sign * trace, prime, order, first, 14)
    five_indices = lift_row_indices(five_sign * trace, 5, 1, 0, 4)
    period = order * prime**13
    crt_digit = (five_indices[-1] - p_indices[-1]) * pow(period, -1, 125) % 125
    row = p_indices[-1] + period * crt_digit
    assert row % period == p_indices[-1] and row % 125 == five_indices[-1]
    p_modulus = prime**14
    original_p = row_trace(row, p_modulus)
    original_five = row_trace(row, 625)
    assert original_p == p_sign * trace % p_modulus and original_five == five_sign * trace % 625
    assert fixed_residue(original_p, prime, 14) == cofactor
    assert (original_five**2 + 1) * pow(2 * prime**2, -1, 625) % 625 == cofactor % 625

    X, Y = fourth_powers(trace, p_modulus)
    original_X, original_Y = fourth_powers(original_p, p_modulus)
    assert (original_X, original_Y) == (X, pow(Y, p_sign, p_modulus))
    slope = principal_discrete_log(X, Y, prime, 14)
    shortest, other = reduced_basis(slope, prime**12)
    norm = squared_length(shortest)
    numerator, denominator = norm_floor
    assert denominator * norm > numerator * prime**12
    for r, t in (shortest, other):
        assert pow(X, r, p_modulus) * pow(Y, t, p_modulus) % p_modulus == 1
        assert pow(original_X, r, p_modulus) * pow(original_Y, p_sign * t, p_modulus) % p_modulus == 1
    return row, norm, p_indices[1]


def paired_five_controls():
    first = matching_case(20976502479253, 9273413118746149, (5, 137, 24109), -1, 1,
                          (3, 23, 67, 57427, 19753), 1049219522053, (1009, 1000))
    second = matching_case(29262486469, 32044069155211, (5, 5, 4053121), -1, -1,
                           (2438540539,), 1755219606, (352, 1000))
    prime, trace, cofactor = 29262486469, 13 * 32044069155211, 101328025
    assert (-trace) % 125 == row_trace(1, 125) == 7
    assert (row_trace(1, 125)**2 + 1) * pow(2 * prime**2, -1, 125) % 125 == cofactor % 125 == 25
    third = matching_case(91861817837, 257077708583959, (5, 101, 113, 11597), 1, 1,
                          (67, 373, 918949), 17769820480, (163, 1000))
    last = matching_case(3443267685593636717, 97698010064560623884711, (5, 5, 53, 51341753), -1, -1,
                         (461, 1867281825159239), 332178116697802376, (776, 1000))
    prime, trace, cofactor = 3443267685593636717, 13 * 97698010064560623884711, 68027822725
    assert (-trace) % 125 == row_trace(1, 125) == 7
    assert (row_trace(1, 125)**2 + 1) * pow(2 * prime**2, -1, 125) % 125 == cofactor % 125 == 100
    return first, second, third, last


def benchmark_subgroup_orders():
    """Count reduced 13^a 29^d in the half-sized hexagon using both signs."""
    results = []
    for exponent, expected in ((227, 28577), (483, 129281), (739, 302561)):
        upper = 29**(3*exponent)
        powers = []
        for base in (13,29):
            entries = []
            value = base**8
            while value < upper:
                entries.append(value)
                value *= base**8
            powers.append(entries)
        first, second = powers
        same_sign = sum(bisect_right(second, (upper-1)//s) for s in first)
        opposite_sign = len(first)*len(second)
        count = 1+2*(len(first)+len(second)+same_sign+opposite_sign)
        assert count == expected
        results.append((exponent, (count+1)//2))
    return results


def benchmark_gap_gcds():
    """Check exact periods of the known factors and sampled shifts on all three original rows."""
    # Each entry gives the prime, its prime-power modulus, and the prime factors
    # of the order of 29^512 at that modulus, including multiplicities.
    factors = {
        227: [(5, 5, ()), (613, 613, (3, 3, 17)),
              (794215501, 794215501, (3, 5, 5, 5, 13, 13, 241))],
        483: [(5, 5, ()), (5, 25, (5,)), (6358997, 6358997, (19, 11953))],
        739: [(5, 5, ()), (61, 61, (3,))],
    }
    checked = 0
    residuals = []
    for exponent, entries in factors.items():
        K = (169 * 29 ** (2 * exponent) + 1) // 2
        known = prod(prime for prime, _, _ in entries)
        assert K % known == 0 and gcd(K // known, known) == 1
        residual = K // known
        assert all(gcd(residual - 1, earlier - 1) == 4 for earlier in residuals)
        residuals.append(residual)
        for prime, modulus, divisors in entries:
            period = prod(divisors)
            assert is_prime(prime) and all(is_prime(factor) for factor in divisors)
            assert pow(29, 512 * period, modulus) == 1
            assert all(pow(29, 512 * (period // factor), modulus) != 1 for factor in set(divisors))
        shifts = {-2, -1, 1, 3, 5, 17, 153, 10000, 227107, 1100000,
                  15273375, 2 ** 30 * 3 ** 15, 10007 * 11953}
        for shift in sorted(shifts):
            if exponent + 256 * shift < 227:
                continue
            expected = prod(prime for prime, _, divisors in entries if shift % prod(divisors) == 0)
            # At the starting row 169*29^(2b) = -1 mod K. Two is a unit.
            actual = gcd(K, pow(29, 512 * shift, K) - 1)
            assert actual == expected
            checked += 1
    return checked


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run this verifier with Python assertions enabled.')
    print(f'Lower bounds for the order of 29^4: {benchmark_subgroup_orders()}.')
    print(f'Exact known-factor periods and {benchmark_gap_gcds()} benchmark-row gcd controls passed.')
    row, _, _, _, norm = paired_benchmark_control()
    print(f'Single-place control: least squared length {norm} > 1.058 times 338573^12.')
    for row, norm, first_square in paired_five_controls():
        print(f'First square row {first_square}, simultaneous CRT row {row}, least squared length {norm}.')
