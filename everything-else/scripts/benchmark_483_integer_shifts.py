#!/usr/bin/env python3
"""Certify wider intervals using polynomials integral on the possible p and c at 483."""
from itertools import accumulate
from math import gcd, isqrt, prod

from benchmark_483_chebyshev import DEGREE, Q, canonical_exponents, certified_blocks, require


LOG_SCALE = 256
WIDTH_DENOMINATOR = 64


def primes_through(limit):
    flags = bytearray(b'\x01')*(limit+1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = b'\x00'*((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if flags[p]]


def denominator_logs(max_degree, variable, use_characters, cofactor_power=5, lift_at_five=False):
    """Lower bounds for 256 log2 of the fixed divisor in each degree."""
    increments = [0]*(max_degree+1)
    require(variable in ('c','p') and cofactor_power in (1,5), 'invalid denominator parameters')
    prime_limit = (2 if variable == 'c' else cofactor_power)*max_degree+1
    for ell in primes_through(prime_limit):
        require(Q % ell != 0, 'a sieve prime divides the actual Q')
        weight = (ell**LOG_SCALE).bit_length()-1
        if use_characters and ell == 2:
            # Inputs lie in one class modulo 8 for c, or modulo 4 for p.
            for k in range(1,max_degree+1):
                increments[k] += (3 if variable == 'c' else 2)*weight
            stride = 2  # The remaining contribution is v_2(k!).
        elif use_characters:
            stride = (ell-1)//(2 if variable == 'c' else gcd(cofactor_power,ell-1))
            if lift_at_five and ell == cofactor_power == 5 and variable == 'p':
                fifths = {pow(x,5,25) for x in range(25) if x % 5}
                residues = {x for x in range(25) if x % 5 and Q*pow(x,-2,25)%25 in fifths}
                require(residues == {2,11,14,23} and len({x % 5 for x in residues}) == stride,
                        'incorrect residue classes modulo 25')
                for k in range(stride,max_degree+1,stride):
                    increments[k] += weight
        else:
            stride = ell  # The ordinary integer-valued shift has denominator k!.
        while stride <= max_degree:
            for k in range(stride,max_degree+1,stride):
                increments[k] += weight
            stride *= ell
    return list(accumulate(increments))


def tail_sums(degree, use_characters, cofactor_power=5, lift_at_five=False):
    k = cofactor_power
    c_logs = denominator_logs((degree+k)//2, 'c', use_characters, k)
    p_logs = denominator_logs((degree+2*(k-1))//k, 'p', use_characters, k, lift_at_five)
    negative, positive = [0], [0]
    for i in range(1,degree+1):
        a, _ = canonical_exponents(-i,k)
        _, b = canonical_exponents(i,k)
        negative.append(negative[-1] + (c_logs[a] if i > 8 else 0))
        positive.append(positive[-1] + (p_logs[b] if i > 5 else 0))
    return negative, positive


def radius_numerator(log_bound, dimension_exponent):
    # (numerator/64)^(D(D+1)/2) <= the determinant gain, using only integers.
    power = log_bound // dimension_exponent
    maximum = (1 << power) * WIDTH_DENOMINATOR**LOG_SCALE
    lo, hi = 1, 1 << ((maximum.bit_length()+LOG_SCALE-1)//LOG_SCALE)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**LOG_SCALE <= maximum:
            lo = mid
        else:
            hi = mid
    require(lo**LOG_SCALE <= maximum < (lo+1)**LOG_SCALE, 'incorrect width factor')
    return lo


def count_cover(blocks, degree, use_characters, cofactor_power=5, lift_at_five=False):
    negative, positive = tail_sums(degree,use_characters,cofactor_power,lift_at_five)
    width_exponent = degree*(degree+1)//2
    chebyshev_gain = LOG_SCALE * degree*(degree-1)//2
    ratios, total = [], 0
    for lo,hi,shift,h in blocks:
        require(shift >= 8 and degree-shift >= 5, 'central Laurent degrees missing')
        gain = chebyshev_gain + negative[shift] + positive[degree-shift]
        numerator = radius_numerator(gain,width_exponent)
        ratios.append(numerator)
        span = 2*(h*numerator//WIDTH_DENOMINATOR)+1
        steps = (hi-lo+span)//span
        require(lo+(steps-1)*span <= hi < lo+steps*span, 'incomplete interval cover')
        total += steps
    return total, min(ratios), max(ratios)


def local_divisor_control(cofactor_power=5):
    """Check the denominator on every admissible local progression in a planted model."""
    planted_p, planted_c = 17, 13
    planted_q = planted_p**2*planted_c**cofactor_power
    for ell in (3,5,7,11,19,31,41):
        for variable in ('c','p'):
            expected_size = (ell-1)//(2 if variable == 'c' else gcd(cofactor_power,ell-1))
            if variable == 'c':
                allowed = [x for x in range(1,ell) if pow(x*planted_q,(ell-1)//2,ell) == 1]
            else:
                powers = {pow(x,cofactor_power,ell) for x in range(1,ell)}
                allowed = [x for x in range(1,ell) if planted_q*pow(x,-2,ell)%ell in powers]
            require(len(allowed) == expected_size and
                    (planted_c if variable == 'c' else planted_p)%ell in allowed, 'incorrect set of residues')
            degree = 2*expected_size+7
            roots = [allowed[j%expected_size] + ell*(j//expected_size) for j in range(degree)]
            stride, valuation = expected_size, 0
            while stride <= degree:
                valuation += degree//stride
                stride *= ell
            values = [prod(x+ell*k-r for r in roots) for x in allowed for k in range(degree,2*degree+1)]
            require(all(v % ell**valuation == 0 for v in values), 'fixed divisor control failed')
            require(any(v % ell**(valuation+1) != 0 for v in values), 'planted divisor not sharp')


def main():
    local_divisor_control()
    blocks = list(certified_blocks())
    expected = {False: (15418387594774305460583697,868,2402),
                True: (710691568698748538907302,18110,239737)}
    for characters in (False,True):
        count,small,large = count_cover(blocks,DEGREE,characters)
        require((count,small,large) == expected[characters], 'incorrect interval or radius certificate')
        print(f'Character restrictions {characters}: {count} intervals, radius factors {small}/64 to {large}/64.')
    lifted = count_cover(blocks,DEGREE,True,lift_at_five=True)
    require(lifted == (707201267133661902972021,18208,239737), 'incorrect modulus-25 certificate')
    print(f'Lifted classes modulo 25: {lifted[0]} intervals, radius factors {lifted[1]}/64 to {lifted[2]}/64.')


if __name__ == '__main__':
    main()
