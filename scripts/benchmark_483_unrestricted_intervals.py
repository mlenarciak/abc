#!/usr/bin/env python3
"""Certify the full size-qualified square-divisor interval cover for Q at exponent 483."""
from math import gcd, isqrt

from benchmark_483_chebyshev import (
    B, DEGREE, LOW_C, Q, REMAINDER, canonical_exponents, certified_blocks, interval_count, require,
)
from benchmark_483_integer_shifts import count_cover, local_divisor_control


# Counts before imposing integer-valued shifts, and after imposing the two tail constructions.
MONOMIAL_COUNT = 73935210054956261923974522741853248631757628787797321274049580499610477331537109995015480144942566830645323707766246734829778753634
CHEBYSHEV_COUNT = 36976632525653339296776513449405483076395512517071773863065577744371735671547741457824591779448687880137148462394450137467982146043
SHIFT_COUNTS = {
    False: (3975704999954074111118896334873962433255065310911224095625387227310770318786288737783928059169003284299402733107567236345912395900, 1188, 3472),
    True: (182797321658375911026633402803102567860365439013703117715603086296543748045734119381146829378744038215474087148296713783989777149, 25611, 606831),
}


def main():
    known = 50*6358997
    require(REMAINDER == 0 and B > known and gcd(Q,known) == 1 and Q % 8 == 5,
            'incorrect residual integer')
    require((B-1)**4 < 29**1449 < B**4 and LOW_C == 3*10**18+1, 'incorrect envelope')
    maximum_c = Q//B**2
    minimum_p = isqrt((Q-1)//maximum_c)+1
    maximum_p = isqrt(Q//LOW_C)
    require(B <= minimum_p <= maximum_p and (minimum_p-1)**2*maximum_c < Q <= minimum_p**2*maximum_c
            and maximum_p**2*LOW_C <= Q < (maximum_p+1)**2*LOW_C, 'incorrect p endpoints')
    require(len(str(minimum_p)) == 530 and len(str(maximum_p)) == 694, 'wrong endpoint sizes')
    # Independently check the determinant exponent for every possible shift.
    A = 0
    for L in range(DEGREE+1):
        a,b = canonical_exponents(-L,1)
        require((a,b) == ((L+1)//2,L%2) and canonical_exponents(L,1) == (0,L), 'wrong basis')
        A += a
        require(A == (L+1)**2//4, 'wrong determinant exponent')
    local_divisor_control(cofactor_power=1)
    blocks = list(certified_blocks(cofactor_power=1))
    require(len(blocks) == 620 and blocks[0].z_lo == minimum_p and blocks[-1].z_hi == maximum_p,
            'incomplete p envelope')
    require(all(a.z_hi+1 == b.z_lo for a,b in zip(blocks,blocks[1:])), 'gap between blocks')
    require((min(b.L for b in blocks), max(b.L for b in blocks)) == (6182,8069), 'incorrect shifts')
    require(interval_count(blocks,DEGREE) == MONOMIAL_COUNT and
            interval_count(blocks,DEGREE,(4095,2048)) == CHEBYSHEV_COUNT,
            'incorrect monomial or Chebyshev baseline')
    for characters in (False,True):
        expected = SHIFT_COUNTS[characters]
        result = count_cover(blocks,DEGREE,characters,cofactor_power=1)
        require(result == expected, 'incorrect integer-valued covering count or radius factor')
        print(f'Character restrictions {characters}, {result[0]} intervals, radius factors {result[1]}/64 to {result[2]}/64.')
    print(f'{len(blocks)} consecutive blocks cover the 530- to 694-digit square-divisor window.')


if __name__ == '__main__':
    main()
