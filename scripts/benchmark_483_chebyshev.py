#!/usr/bin/env python3
"""Certify centered interval counts for Q = p²c⁵ at exponent 483 using integer comparisons."""
from functools import cache
from math import isqrt, log2
from typing import NamedTuple


DEGREE = 8191
LOW_C = 3*10**18 + 1
Q, REMAINDER = divmod(1 + 169*29**966, 50*6358997)
B = isqrt(isqrt(29**1449)) + 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fifth_root(n):
    low, high = 0, 1 << ((n.bit_length()+4)//5)
    while low+1 < high:
        mid = (low+high)//2
        if mid**5 <= n:
            low = mid
        else:
            high = mid
    require(low**5 <= n < (low+1)**5, 'incorrect fifth root')
    return low


R = fifth_root(Q//B**2)


def canonical_exponents(e, cofactor_power=5):
    """The pair (a,b) with k*b-2*a=e after eliminating every factor p²cᵏ."""
    k = cofactor_power
    require(k in (1,5), 'unsupported cofactor power')
    if e < 0:
        b = e % 2
        a = (k*b-e)//2
    else:
        a = (-((k+1)//2)*e) % k
        b = (e+2*a)//k
    require(k*b-2*a == e and min(a,b) >= 0 and (a < k or b < 2), 'incorrect monomial')
    return a,b


class Block(NamedTuple):
    z_lo: int
    z_hi: int
    L: int
    h: int


def certified_blocks(degree=DEGREE, low_c=LOW_C, alpha_num=10000, alpha_den=7299, cofactor_power=5):
    """Yield the inclusive z-block, Laurent shift L and certified monomial half-width h."""
    D, n = degree, degree+1
    require(cofactor_power in (1,5), 'unsupported cofactor power')
    max_c = R if cofactor_power == 5 else Q//B**2
    require(D >= 16 and 0 < alpha_den <= alpha_num and 1 <= low_c <= max_c, 'invalid parameters')
    z_min = isqrt((Q-1)//max_c) + 1
    z_max = isqrt(Q//low_c)
    require((z_min-1)**2*max_c < Q <= z_min**2*max_c and z_max**2*low_c <= Q < (z_max+1)**2*low_c,
            'incorrect z endpoints')
    # Prefix sums give A_L = sum of a_e-((k-1)/2)*b_e over -L <= e <= D-L.
    prefix = [0]
    for e in range(-D,D+1):
        a,b = canonical_exponents(e,cofactor_power)
        prefix.append(prefix[-1] + a-((cofactor_power-1)//2)*b)
    q_shift = Q.bit_length()-12
    q_upper = (Q >> q_shift) + 1
    require(Q < q_upper << q_shift, 'incorrect upper bound for Q')
    log_q = log2(q_upper) + q_shift
    log_alpha = log2(alpha_num/alpha_den)
    alpha_upper = n**2 * alpha_num**D
    alpha_lower = alpha_den**D

    @cache
    def numerator(exponent):
        return alpha_upper * q_upper**exponent

    lo = z_min
    while lo <= z_max:
        step = max(1, lo >> 4) if lo < z_min << 7 else lo
        hi = z_max if lo+step >= z_max else lo+step-1
        z_shift = max(0,lo.bit_length()-12)
        z_lower = lo >> z_shift
        require((z_lower << z_shift) <= lo, 'incorrect lower bound for z')
        log_z = log2(z_lower) + z_shift
        # Floating point only proposes a shift, a binary scale and a starting mantissa.
        theta = max(0.0,min(1/cofactor_power,(log_q-2*log_z)/log_q))
        center = int((1-cofactor_power*theta)*D)
        choices = []
        for L in range(max(1,center-12), min(D,center+13)):
            A = prefix[2*D-L+1] - prefix[D-L]
            exponent = (4*A+n-1)//n
            if exponent < 0:
                continue
            require(exponent*n >= 4*A, 'invalid rounding of determinant exponent')
            estimate = (4*L*log_z - exponent*log_q - 2*log2(n) - D*log_alpha)/(2*D)
            choices.append((estimate,L,exponent))
        require(bool(choices), 'no admissible shift')
        estimate,L,exponent = max(choices, key=lambda x:x[0])
        h_shift = max(0,int(estimate)-9)
        mantissa = max(1,int(2**(estimate-h_shift)))
        # Bound n² α^D h^(2D) Q^(4A/n) strictly below lo^(4L).
        # The powers of two cancel before either scaled integer is formed.
        shift = 4*L*z_shift - exponent*q_shift - 2*D*h_shift
        lhs = numerator(exponent) << max(0,-shift)
        rhs = (alpha_lower * z_lower**(4*L)) << max(0,shift)
        while mantissa > 0 and lhs*mantissa**(2*D) >= rhs:
            mantissa -= 1
        while lhs*(mantissa+1)**(2*D) < rhs:
            mantissa += 1
        require(mantissa > 0 and lhs*mantissa**(2*D) < rhs, 'uncertified half-width')
        yield Block(lo,hi,L,mantissa << h_shift)
        lo = hi+1


def interval_count(blocks, degree, multiplier=(1,1)):
    a,b = multiplier
    require(0 < b <= a and a**(degree+1) <= b**(degree+1) * 2**(degree-1),
            'half-width multiplier exceeds the Chebyshev determinant saving')
    count = 0
    for lo,hi,_,h in blocks:
        radius = a*h//b
        span = 2*radius+1
        steps = (hi-lo+span)//span
        require(lo+(steps-1)*span <= hi < lo+steps*span, 'incomplete interval block')
        count += steps
    return count


def main():
    require(REMAINDER == 0 and (B-1)**4 < 29**1449 < B**4 and R**5*B**2 <= Q < (R+1)**5*B**2,
            'incorrect cofactor or size window')
    require(99*100-51**2 == 7299, 'incorrect LLL parameters')
    blocks = list(certified_blocks())
    require(blocks[0].z_lo == isqrt((Q-1)//R)+1 and blocks[-1].z_hi == isqrt(Q//LOW_C),
            'incorrect cover endpoints')
    require(all(a.z_hi+1 == b.z_lo for a,b in zip(blocks,blocks[1:])), 'gap between blocks')
    expected = {(1,1):214673393391718925523845188, (15,8):114492476475583426946050805,
                (4095,2048):107362908343404239187505519}
    for ratio, wanted in expected.items():
        count = interval_count(blocks,DEGREE,ratio)
        require(count == wanted, 'incorrect total interval count')
        print(f'{len(blocks)} blocks, half-width multiplier {ratio[0]}/{ratio[1]}, {count} intervals')


if __name__ == '__main__':
    main()
