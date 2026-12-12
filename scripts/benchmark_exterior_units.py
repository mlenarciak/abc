"""Finite arithmetic controls for the exterior 5-adic unit of a benchmark row."""

from collections import Counter
from math import gcd, isqrt, lcm, prod


def row_mod(index, modulus):
    exponent = 2 * (227 + 256 * index)
    return (1 + 169 * pow(29, exponent, modulus)) % modulus


def factors(n):
    ans = []
    for p in range(2, isqrt(n) + 1):
        if n % p:
            continue
        ans.append(p)
        while n % p == 0:
            n //= p
    if n > 1:
        ans.append(n)
    return ans


def truncated(index, prime, cap):
    residue = row_mod(index, prime**cap)
    if residue == 0:
        return cap
    value = 0
    while residue % prime == 0:
        residue //= prime
        value += 1
    return value


def prime_to_five(n):
    while n % 5 == 0:
        n //= 5
    return n


def unit_digit(index):
    modulus = 25
    while True:
        residue = row_mod(index, modulus)
        if residue:
            return residue // (modulus // 5)
        modulus *= 5


def chi(digit):
    assert digit in (1, 2, 3, 4)
    return 1 if digit in (1, 4) else -1


def finite_disks():
    # The hit periods at 821 and 101 contain 5 and 25, respectively.
    primes = (2, 101, 137, 821)
    cap = 2
    stride = lcm(*(prime_to_five((q - 1) * q ** (cap - 1)) for q in primes))
    firsts = (0, 4, 12, 105, 2299, 6009)
    modulus = 5**4
    assert gcd(stride, 5) == 1
    checks = 0
    for start in firsts:
        output = Counter()
        for n in range(modulus):
            index = start + stride * n
            f = row_mod(index, 5 * modulus) // 5
            part = prod(q ** truncated(index, q, cap) for q in primes)
            output[f * pow(part, -1, modulus) % modulus] += 1
        assert output == Counter(range(modulus))
        checks += modulus
    return checks


def character_discrepancy():
    # Each progression is 5-free. One step contains two very large prime powers.
    steps = (1, 2, 137**4 * 197**3 * 17, 25381842388966727293)
    total = 0
    for start in (0, 1, 12, 134, 7207477343709579727):
        for step in steps:
            values = [chi(unit_digit(start + step * n)) for n in range(721)]
            sums = [0]
            for value in values:
                sums.append(sums[-1] + value)
            for size in (1, 4, 5, 6, 24, 25, 26, 123, 124, 125, 126, 313, 625):
                levels, power = 0, 1
                while power < size:
                    power *= 5
                    levels += 1
                bound = 4 * levels + 1
                for left in range(len(values) - size + 1):
                    discrepancy = abs(sums[left + size] - sums[left])
                    assert discrepancy <= bound
                    total += 1
    return total


def primitive_character_disks():
    # A primitive character modulo 5^c cancels on each of the cosets below.
    # Test the exact finite counts that imply cancellation, using integer residues.
    checked = 0
    for c in (2, 3, 4):
        modulus = 5**c
        units = [u for u in range(modulus) if u % 5]
        for a in range(c):
            width = 5**a
            zero_seed = next(j for j in range(width) if row_mod(j, 5*width) == 0)
            step = 17*width
            for layer in (0, 1):
                local_mod = 5**(a + layer + c + 1)
                counts = Counter()
                for n in range(5**(layer+c)):
                    j = zero_seed + step*n
                    residue = row_mod(j, local_mod) // (5*width)
                    u, rem = divmod(residue, 5**layer)
                    if rem == 0 and u % 5:
                        counts[u % modulus] += 1
                assert counts == Counter(units)
                checked += 1
            for layer in range(a):
                seed = next(j for j in range(width)
                            if row_mod(j, 5**(2+layer)) in (5**(1+layer), 2*5**(1+layer),
                                                            3*5**(1+layer), 4*5**(1+layer)))
                divisor = 5**(1+layer)
                first = row_mod(seed, divisor*modulus) // divisor
                expected = [u for u in units if (u-first) % 5**(a-layer) == 0]
                actual = [row_mod(seed+step*n, divisor*modulus) // divisor
                          for n in range(5**(c-a+layer))]
                assert Counter(actual) == Counter(expected)
                checked += 1
    return checked


def locals_and_progression():
    rows = ((137, 2299, 2, 319073, 117), (197, 21, 1, 9653, 125),
            (557, 127, 1, 77423, 434), (653, 105, 1, 106439, 417))
    residue, step = 7207477343709579727, 25381842388966727293
    for q, index, value, period, digit in rows:
        assert factors(q) == [q]
        modulus = q ** (value + 1)
        assert row_mod(index, modulus) == digit * q**value
        assert pow(29, 512 * period, modulus) == 1
        assert all(pow(29, 512 * (period // p), modulus) != 1 for p in factors(period))
        assert step % period == 0 and (residue - index) % period == 0
        assert row_mod(residue, modulus) == digit * q**value
    assert step == lcm(*(row[3] for row in rows)) and gcd(step, 5) == 1


def high_baseline():
    # Uniformity in the step must allow ordinary hits with large E.
    q, ordinary_period, j0 = 137, 17, 4
    period = ordinary_period
    for level in range(1, 5):
        modulus = q ** (level + 1)
        candidates = [j0 + period * a for a in range(q)
                      if row_mod(j0 + period * a, modulus) == 0]
        assert len(candidates) == 1
        j0 = candidates[0]
        period *= q
    step = ordinary_period * q**3
    assert pow(29, 512 * step, q**5) % q**4 == 1
    assert pow(29, 512 * step, q**5) != 1
    # The square-hit seed lies below E=4, and its valuation stays constant.
    assert all(truncated(2299 + step * n, q, 5) == 2 for n in range(2 * q))
    # On a high-root seed every term has valuation at least E, with a unique next lift.
    values = Counter(truncated(j0 + step * n, q, 5) for n in range(q))
    assert values == {4: q - 1, 5: 1}


def projected_binary_rank(start, step, count):
    """Use exact odd valuations in two specified prime classes as binary columns."""
    basis = {}
    nonzero = 0
    entries = 0
    for q in range(1001, 20001):
        if q % 20 not in (13, 17) or factors(q) != [q]:
            continue
        modulus = q*q
        residue = (row_mod(start, modulus)-1) % modulus
        jump = pow(29, 512*step, modulus)
        column = 0
        for index in range(count):
            if (1+residue) % q == 0:
                valuation = 1
                if residue + 1 == modulus:
                    valuation = 2
                    level = modulus*q
                    while row_mod(start+step*index, level) == 0:
                        valuation += 1
                        level *= q
                if valuation % 2:
                    column |= 1 << index
                    entries += 1
            residue = residue*jump % modulus
        if column:
            nonzero += 1
        while column:
            pivot = column.bit_length()-1
            if pivot not in basis:
                basis[pivot] = column
                break
            column ^= basis[pivot]
    return nonzero, len(basis), entries


def exact_order(base, modulus, order):
    assert pow(base, order, modulus) == 1
    assert all(pow(base, order // ell, modulus) != 1 for ell in factors(order))


def prescribed_hit(prime, index_modulus, residue, order, first, first_square, digit):
    assert factors(prime) == [prime]
    precision = 512 * index_modulus
    assert (prime - 1) % (4 * precision) == 0
    exponent = (prime - 1) // precision
    symbol = pow(29, exponent, prime)
    exact_order(symbol, prime, precision // 2)
    assert pow(13, exponent, prime) * pow(symbol, 227 + 256 * residue, prime) % prime == 1
    base = pow(29, 512, prime**2)
    exact_order(base, prime, order)
    assert 0 <= first < order and row_mod(first, prime) == 0
    assert pow(base, order, prime**2) != 1
    assert 0 <= first_square < prime * order
    assert first_square % order == first
    assert row_mod(first_square, prime**3) == prime**2 * digit
    assert 0 < digit < prime
    assert first % index_modulus == first_square % index_modulus == residue
    assert prime**4 < 29**(3 * 227)


def prescribed_witnesses():
    small = [q for q in range(2, 137) if q % 20 in (13, 17) and factors(q) == [q]]
    assert small == [13, 17, 37, 53, 73, 97, 113]
    for q in small:
        assert all(row_mod(index, q) for index in range(q - 1))
    assert row_mod(3, 25) == 20 and pow(29, 512 * 5, 25) == 1
    for index, q, digit in ((891_958, 6_277, 3_966), (1_195_135_393_836_598, 43_913, 5_927)):
        assert factors(q) == [q] and q % 20 in (13, 17)
        assert row_mod(index, q**2) == q * digit and 0 < digit < q
    q = 879_617
    assert factors(q) == [q] and q % 20 == 17
    exact_order(pow(29, 512, q), q, 1718)
    assert row_mod(1474, q**2) == q * 803_318
    assert pow(29, 512 * 1718 * q, q**2) == 1


def finite_row():
    n = 1 + 169 * 29**966
    known = 2 * 25 * 6358997
    cofactor, rem = divmod(n, known)
    assert rem == 0 and gcd(cofactor, known) == 1
    assert cofactor % 600 == 53
    reduced = {cofactor * pow(p*p, -1, 120) % 120 for p in range(120) if gcd(p, 120) == 1}
    assert reduced == {53, 77}
    fifth_powers = {pow(a, 5, 25) for a in range(25) if a % 5}
    cofactor_units = {p: cofactor * pow(p*p, -1, 25) % 25 for p in range(25) if p % 5}
    assert {p: k for p, k in cofactor_units.items() if k in fifth_powers} == {2: 7, 11: 18, 14: 18, 23: 7}
    assert row_mod(0, 25) == 15 and pow(29, 512 * 5, 25) == 1
    assert fifth_powers == {1, 7, 18, 24}
    exceptional_residues = {2, 11, 14, 23}
    for level, allowed in ((25, {2, 11, 14, 23}), (125, {2, 11, 114, 123}),
                           (625, {114, 123, 502, 511}), (3125, {739, 1373, 1752, 2386})):
        units = [a for a in range(level) if a % 5]
        high_powers = {pow(a, level // 5, level) for a in units}
        assert {a for a in units if cofactor * pow(a, -2, level) % level in high_powers} == allowed
        fifths = {pow(a, 5, level) for a in units}
        assert all((cofactor * pow(a, -2, level) % level in fifths) == (a % 25 in exceptional_residues) for a in units)
    near_prime_models(cofactor, exceptional_residues)


def near_prime_models(cofactor, exceptional_residues):
    small_modulus = 8*3*13*29
    modulus = 125*small_modulus
    odd_part = modulus // 8
    two_power = 2**1152
    least_candidate = isqrt(isqrt(29**1449))+1
    residues = set()
    # The three table entries select a Proth prime P and a residual prime r.
    for index, (offset, witness, r) in enumerate(((250, 37, 1003923413), (613, 5, 1002321917),
                                                 (222, 5, 1005036317), (591, 7, 1000756613))):
        w = cofactor + index*small_modulus
        p_class = pow(cofactor, 3, modulus)*pow(w, 5, modulus) % modulus
        odd_k = (p_class-1)*pow(two_power, -1, odd_part) % odd_part
        if odd_k % 2 == 0:
            odd_k += odd_part
        target = isqrt(cofactor // r**5)
        step = 2*odd_part
        k = odd_k + step*((target // two_power - odd_k) // step + 1 + offset)
        p = 1+two_power*k
        assert k % 2 == 1 and 0 < k < two_power
        # The order of the witness at every prime divisor is a multiple of 2^1152.
        assert pow(witness, (p-1)//2, p) == p-1
        assert factors(r) == [r] and r > 10**9
        assert p % modulus == p_class and r % modulus == pow(cofactor, -1, modulus)*pow(w, -2, modulus) % modulus
        assert p % 8 == 1 and r % 8 == 5 and 10**680 <= p < 10**681
        assert least_candidate <= p and (10**9+1)*p*p <= cofactor
        assert r**5 <= cofactor // least_candidate**2
        difference = p*p*r**5 - cofactor
        assert difference % modulus == 0 and 0 < difference and difference*10**325 < cofactor
        residues.add(p % 25)
    assert residues == exceptional_residues
    print('Four 681-digit primes in the 483 size window give fifth-power cofactor models')
    print('matching modulus 1,131,000 and relative height within 10^-325, all strictly above the true cofactor.')


def first_hit_digits():
    # Exact negative-Pell controls with s<p. Their U need not be a benchmark trace.
    controls = ((5, 7, 1), (29, 41, 1), (37, 117, 5), (101, 515, 13),
                (197, 1393, 25), (281, 4443, 125), (389, 4005, 53))
    for p, u, s in controls:
        assert factors(p) == [p] and p % 4 == 1 and 0 < s < p and u*u+1 == 2*s*p*p
        assert pow(u, p-1, p**4) == 1+s*p**2+(p-s)*p**3
    # These are actual benchmark square hits. Their cofactors exceed p,
    # so retain the general congruence with its carries.
    for p, j in ((101, 712), (137, 2299), (1_296_547_841, 1_195_135_393_836_598)):
        modulus = p**4
        u = 13*pow(29, 227+256*j, modulus) % modulus
        cofactor_mod_p2, rem = divmod(row_mod(j, modulus), p**2)
        assert rem == 0
        s = cofactor_mod_p2*pow(2, -1, p*p) % (p*p)
        assert 0 < s and (pow(u, p-1, modulus)-1-s*p*p+s*p**3) % modulus == 0
    print('Seven small-cofactor negative-Pell controls and three actual benchmark square hits match the fourth-modulus formula.')


def first_independent_monomial():
    # Test the order theorem under its algebraic hypotheses on shorter exponents.
    # None of these controls is asserted to be a size-qualified benchmark hit.
    for p, b in ((19, 3), (41, 2), (43, 4), (167, 5), (419, 11)):
        assert factors(p) == [p] and p > 2*b*b
        u = 13*29**b
        assert pow(29, p-1, p*p) != 1
        assert pow(u, p-1, p*p) == 1 and pow(u, p-1, p**3) != 1
        n = (p+b-1)//b
        bound = 13**n * 29**(b*n-p)
        a, power13 = 0, 1
        while power13 <= bound:
            v, value = 0, power13
            while value <= bound:
                if v != b*a:
                    assert (pow(value, p-1, p*p) == 1) == (value == bound)
                if 1 < value < bound:
                    assert pow(value, p-1, p**3) != 1
                v, value = v+1, value*29
            a, power13 = a+1, power13*13
    print('Five regular-prime controls exhaust every positive {13,29}-unit through the first independent relation.')


def simultaneous_orders():
    # The first square at this p is too late for the size cutoff. Its odd
    # cofactor prime provides a nontrivial control for both order congruences.
    p, q, j = 1_296_547_841, 43_913, 1_195_135_393_836_598
    b = 227+256*j
    n = 5489
    exact_order(pow(29, 4, q), q, n)
    assert row_mod(j, q*q) == q*5927 and row_mod(j, p*p) == 0
    q13 = (pow(13, p-1, p*p)-1)//p
    q29 = (pow(29, p-1, p*p)-1)//p
    assert q29 == 817399457 and (q13+b*q29) % p == 0 and gcd(p,n) == 1
    for u in (-2, 0, 3):
        for offset in (0, n, p, p*n, -p*n, 2*p*n, n*p+1):
            v = b*u+offset
            zq = pow(13, u, q)*pow(29, v, q) % q
            zp = pow(13, u, p*p)*pow(29, v, p*p) % (p*p)
            assert (pow(zq, 4, q) == 1) == (offset % n == 0)
            assert (pow(zp, p-1, p*p) == 1) == (offset % p == 0)
            assert (pow(zq, 4, q) == pow(zp, p-1, p*p) == 1) == (offset % (p*n) == 0)
    print('The orders at the square prime and its cofactor prime intersect in the exact modulus p*5489.')


def fifth_power_square_hit():
    p, q = 101, 269
    assert factors(p) == [p] and factors(q) == [q]
    symbol = pow(29, 4, p)
    assert symbol == pow(13, 4, p) == 79
    exact_order(symbol, p, 25)
    assert symbol * pow(symbol, 227 + 256*12, p) % p == 1
    assert row_mod(12, 250) == 110 and pow(29, 512*25, 250) == 1
    possible = [r for r in range(6, 61) if r % 4 == 1 and factors(r) == [r]]
    assert all(all(row_mod(j, r) for j in range(r-1)) for r in possible)
    base = pow(29, 512, p**2)
    exact_order(base, p, 25)
    assert pow(base, 25, p**2) != 1 and 712 < 25*p
    assert row_mod(712, p**3) == 40*p**2 and row_mod(712, q**2) == 187*q
    assert row_mod(712, 250*p**2) // (10*p**2) % 25 == 11
    assert q % 25 not in {1, 7, 18, 24}


if __name__ == '__main__':
    print(f'{finite_disks()} fixed-prime-power 5-adic disk residues permuted exactly.')
    print(f'{character_discrepancy()} interval character discrepancies checked.')
    print(f'{primitive_character_disks()} complete primitive-character disk counts checked through modulus 625.')
    locals_and_progression()
    high_baseline()
    prescribed_hit(36_261_889, 2, 1, 35_412, 5_873, 1_069_553_457_905, 27_830_330)
    prescribed_hit(1_296_547_841, 10, 8, 1_266_160, 891_958, 1_195_135_393_836_598, 317_145_175)
    prescribed_witnesses()
    print('The two even-modulus prime sets, first ordinary and square hits, and exterior witnesses passed.')
    first_hit_digits()
    first_independent_monomial()
    simultaneous_orders()
    finite_row()
    fifth_power_square_hit()
    print('The first square at 101 preserves a non-fifth-power unit. The four exceptional classes at 483 matched.')
    for start, step, expected in ((0, 1, (131, 129, 277)), (2299, 2329, (125, 125, 261))):
        result = projected_binary_rank(start, step, 2048)
        assert result == expected
        print(f'2048 rows j={start}+{step}n, primes 1000<q<=20000: '
              f'{result[0]} nonzero columns, binary rank {result[1]}, {result[2]} odd entries.')
    print('Four simultaneous valuation periods, both high-step lifting cases, 483 and the 5-divisible-step control passed.')
