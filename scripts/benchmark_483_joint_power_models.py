#!/usr/bin/env python3
"""Verify eight signed Gaussian prime models for the exponent-483 cofactor using Python and PARI/GP."""
from math import gcd, isqrt, lcm

from benchmark_483_gaussian_controls import (
    GAUSSIAN_MODULUS, moving_quartic, multiply, norm, primary, prove_primes, require,
)


# For each norm class, give the two coordinate residues modulo lcm(1,...,349),
# then the coordinate offsets for the product below Q and the product above Q.
FAMILIES = (
    {
        'r': 155808171171786931145109540282896450945779713325205691397171749197957,
        'beta': (-12428792699712604295061478709173249, -1154678829526896809871196867623134),
        'residual_obstruction': (79, 57),
        'moving_degree_at_p': 3,
        'first_failure_at_p': 59,
        'classes': {
            2: (
                6397579561798160158851434466462065466888258887046637930293688225494316336903867167590764070720188357095556033405599529429136928783090411367097960197669,
                2659541090519057380922325117533881361860012356846132646708833330926217764503297707674832338062516232027767402056791939963423805902488358337717437081604,
                ((5, -1), (233, 5)),
            ),
            23: (
                3038203518078516782050939781877904225639451190672110006358160630285503995989676874394363073069633692620441121585148751831201139901776526695736704406053,
                4985262966940348949476513745322916067339956146643882747894967819916934000520814064503109951820592538202846956394027093685071659743397970802505998783492,
                ((88, -3), (0, 3)),
            ),
        },
    },
    {
        'r': 174662413653082062566040671972259024710214813467543625134408778266213,
        'beta': (11778904466824187231635197164766223, 5993314876970112278926780420007522),
        'residual_obstruction': (13, 12),
        'moving_degree_at_p': 21,
        'first_failure_at_p': None,
        'classes': {
            11: (
                2096324345549881264022353347543783080285943057816129088194835377548403558235501760132298405296860406942724085036426218495631283819308475941348320923181,
                6769277214974002646435904923814966316540553933937989056574504000597714930837966114132782197395921619232116655076588593071511848564733783348048002082820,
                ((1222, -2), (1986, 5)),
            ),
            14: (
                1321083720076117407837623804947438178459295127883545721132790547884831479562996307856205867377501638217697566924014500588415332539005271786418800355885,
                2505453774868301437419892439535069356493990319308780537733257437448068498139186126614273238839448391244470805458324144581824116523066160495935638962692,
                ((354, -3), (215, 4)),
            ),
        },
    },
)

ODD_PRIMES = tuple(
    ell for ell in range(3, 350, 2) if all(ell % d for d in range(2, isqrt(ell) + 1))
)


def quintic(z, modulus):
    square = multiply(z, z, modulus)
    return multiply(multiply(square, square, modulus), z, modulus)


def psi(n):
    """Exponent of i in the quartic character modulo 6032, computed independently from its tables."""
    j2 = next(j for j in range(4) if n % 16 in (pow(5, j, 16), -pow(5, j, 16) % 16))
    j13 = next(j for j in range(12) if pow(2, j, 13) == n % 13)
    j29 = next(j for j in range(28) if pow(2, j, 29) == n % 29)
    return (j2 + j13 + j29) % 4


def check_moving_powers(n, expected_degree):
    degree = gcd(483, n - 1)
    require(degree == expected_degree and pow(13, (n - 1) // degree, n) == 1,
            '483rd-power condition failed')
    progression_unit = -pow(13 * 29**227, -2, n) % n
    require(pow(progression_unit, (n - 1) // gcd(512, n - 1), n) == 1,
            '512th-power progression condition failed')


def first_failed_odd_power(u, n):
    """First odd prime ell through 349 for which u is not an ell-th power modulo prime n."""
    for ell in ODD_PRIMES:
        if (n - 1) % ell == 0 and pow(u, (n - 1) // ell, n) != 1:
            return ell
    return None


def check_residual_obstruction(u, r, ell, index):
    require(first_failed_odd_power(u, r) == ell, 'incorrect first failed power at the residual')
    c13, c29 = (pow(a, (r - 1) // ell, r) for a in (13, 29))
    hits = [b for b in range(ell) if c13 * pow(c29, b, r) % r == 1]
    require(c13 != 1 and c29 != 1 and hits == [index] and 483 % ell != index,
            'incorrect forced exponent class')


def main():
    u = 13 * 29**483
    known, gamma = 50 * 6358997, (17261, 4473)
    q, remainder = divmod(u*u + 1, known)
    real, left = divmod(gamma[0]*u + gamma[1], known)
    imag, right = divmod(gamma[0] - gamma[1]*u, known)
    require(remainder == left == right == 0 and norm(gamma) == known
            and norm((real, imag)) == q and primary((real, imag)), 'incorrect cofactor')
    lower = isqrt(isqrt(29**1449)) + 1
    min_residual = 3*10**18 + 1
    cap = isqrt(q // min_residual**5)
    modulus = lcm(*range(1, 350))
    m = GAUSSIAN_MODULUS
    require(m == 42_978_000 and psi(q) == 0, 'incorrect fixed data')

    primes = set()
    results = []
    for family in FAMILIES:
        r, beta = family['r'], family['beta']
        require(norm(beta) == r and primary(beta) and moving_quartic(beta), 'bad residual Gaussian prime')
        require(min_residual <= r and lower**2*r**5 <= q and r % 16 == 5, 'residual size or class mismatch')
        require(psi(r) == 0 and all(pow(q*r, (ell - 1) // 2, ell) == 1 for ell in ODD_PRIMES),
                'kernel character mismatch')
        check_moving_powers(r, 1)
        check_residual_obstruction(u, r, *family['residual_obstruction'])
        primes.add(r)
        target = isqrt(q // r**5)
        beta_fifth = quintic(beta, m)
        for cls, (a, b, offsets) in family['classes'].items():
            require(0 <= a < modulus and 0 <= b < modulus and len(offsets) == 2, 'invalid model data')
            x0 = a + modulus*((isqrt(target // 2) - a) // modulus)
            for sign, (dx, dy) in zip((-1, 1), offsets):
                x = x0 + dx*modulus
                y0 = b + modulus*((isqrt(target - x*x) - b) // modulus)
                alpha = (x, y0 + dy*modulus)
                p = norm(alpha)
                require(primary(alpha) and moving_quartic(alpha), 'bad Gaussian square prime')
                require(lower <= p <= cap and len(str(p)) == 533 and p % 25 == cls and p % 16 == 9
                        and gcd(p, r) == 1, 'square-prime size or class mismatch')
                check_moving_powers(p, family['moving_degree_at_p'])
                require(first_failed_odd_power(u, p) == family['first_failure_at_p'],
                        'incorrect first failed odd-prime power at the square prime')
                local = multiply(multiply(alpha, alpha, m), beta_fifth, m)
                require(local == (real % m, imag % m) and multiply(gamma, local, m) == (u % m, 1),
                        'Gaussian congruence failed')
                delta = p*p*r**5 - q
                require(sign*delta > 0 and delta % modulus == 0, 'incorrect rational congruence or sign')
                require(abs(delta)*10**114 < q <= abs(delta)*10**115, 'incorrect discrepancy bin')
                primes.add(p)
                results.append((cls, sign, family['moving_degree_at_p']))

    expected = {(cls, sign, 3 if cls in (2, 23) else 21) for cls in (2, 11, 14, 23) for sign in (-1, 1)}
    require(set(results) == expected and len(results) == 8 and len(primes) == 10, 'incomplete prime model coverage')
    prove_primes(sorted(primes))
    for cls, sign, degree in sorted(results):
        print(f'P mod 25 = {cls:2}, sign = {sign:+}, gcd(483,P-1) = {degree}, relative error < 10^-114')
    print('Eight signed models and ten ECPP certificates passed.')


if __name__ == '__main__':
    main()
