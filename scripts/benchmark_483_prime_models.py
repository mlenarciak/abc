"""Verify local rational prime models P²r⁵ for the exponent-483 cofactor."""
from functools import cache
from math import gcd, isqrt, lcm, prod


# For each class the pair of offsets straddles the exact real target sqrt(Q/r^5).
# Each offset is accompanied by a Proth witness and a decimal relative-error exponent.
FIRST_R = 193885960850977029560926254788604296226826213385183096351172295626917
SECOND_R = 669926630438408832145117700490377875131527831982677327473052823562853
MODELS = {
    SECOND_R: {14: ((-125, 3, 113), (87, 3, 113)), 11: ((-78, 3, 114), (399, 3, 113))},
    FIRST_R: {23: ((-6, 3, 115), (112, 3, 114)), 2: ((-91, 3, 114), (89, 3, 114))},
}
ORDER_CERTIFICATES = {
    540311284400687: (5, (2, 53, 607, 8397489733)),
    1465358133239630999: (13, (2, 499, 18345289, 80036609)),
    4966986630236887674912035706865537: (13, (2, 2, 2, 2, 2, 2, 2, 3, 11, 11, 23, 37, 443, 569, 922331, 540311284400687)),
    7493251201718142724543842562864948717412283924462857673851872663: (5, (2, 3, 7, 13, 127, 14846947, 1465358133239630999, 4966986630236887674912035706865537)),
    SECOND_R: (2, (2, 2, 7, 31, 103, 7493251201718142724543842562864948717412283924462857673851872663)),
    857135846053: (13, (2, 2, 3, 3, 3, 35573, 223103)),
    34207350112183: (3, (2, 3, 13, 23, 3943, 4835821)),
    106800711931338251592448063: (3, (2, 3, 3, 3, 3, 137, 17377, 323083, 857135846053)),
    254185694396585038790026389941: (2, (2, 2, 5, 7, 17, 106800711931338251592448063)),
    7298335058266574327629616103451: (2, (2, 3, 3, 5, 5, 17, 37, 157, 5503, 872453, 34207350112183)),
    FIRST_R: (2, (2, 2, 7, 7, 31, 103, 167, 254185694396585038790026389941, 7298335058266574327629616103451)),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


@cache
def prime(n):
    if n < 10**10:
        return n > 1 and all(n % k for k in range(2, isqrt(n)+1))
    witness, factors = ORDER_CERTIFICATES[n]
    require(prod(factors) == n-1 and all(prime(q) for q in factors), 'bad prime factorization')
    return (pow(witness, n-1, n) == 1 and
            all(pow(witness, (n-1)//q, n) != 1 for q in set(factors)))


def main():
    q, remainder = divmod(1+169*29**966, 50*6358997)
    require(remainder == 0, 'incorrect cofactor')
    B = isqrt(isqrt(29**1449))+1
    cutoff = 3*10**18
    c_max = 2392924049861725478977501999388553333534411094541985795621886929049403
    require(c_max**5 <= q // B**2 < (c_max+1)**5, 'incorrect fifth-root endpoint')
    z_max = isqrt(c_max // (cutoff+1))
    require(z_max == 28242545033227945491854998 and z_max < (10**9+1)**3,
            'incorrect bound on the square part of c')
    require(isqrt(z_max) == 5314371555812 and (cutoff+1)*(10**9+1)**2 > 3*10**36,
            'incorrect composite or squarefree threshold')
    require((cutoff+1)*(10**10+1)**2 > 3*10**38 and c_max < (10**10+1)**7,
            'incorrect bounds from extended trial division')
    require((10**10+1)**34 <= q//B**2 < (10**10+1)**35, 'incorrect unrestricted multiplicity bound')
    cap = isqrt(q//(cutoff+1)**5)
    odd_primes = [p for p in range(3,350,2) if prime(p)]
    odd_modulus = lcm(*range(1,350)) // 256
    all_classes, precisions = set(), []
    for r, classes in MODELS.items():
        require(prime(r) and r % 16 == 5 and cutoff < r and B*B*r**5 <= q, 'bad r')
        target = isqrt(q//r**5)
        two = 1 << ((target.bit_length()+1)//2+1)
        roots = []
        for p in odd_primes:
            require(pow(q*r, (p-1)//2, p) == 1, 'a quadratic character differs')
            v = p
            while v*p <= 349:
                v *= p
            choices = [x for x in range(1,v) if (x*x*pow(r,5,v)-q) % v == 0]
            require(len(choices) == 2, 'missing local square root')
            roots.append((p,v,choices))
        require(prod(v for _,v,_ in roots) == odd_modulus, 'incomplete odd prime-power coverage')
        found = set()
        for side in (0,1):
            residue = 0
            for p,v,choices in roots:
                complement = odd_modulus // v
                x = choices[side if p == 5 else 0]
                residue += x * complement * pow(complement,-1,v)
            residue %= odd_modulus
            cls = residue % 25
            found.add(cls)
            all_classes.add(cls)
            k0 = (residue-1)*pow(two,-1,odd_modulus) % odd_modulus
            if k0 % 2 == 0:
                k0 += odd_modulus
            step = 2*odd_modulus
            base = k0 + step*((target//two-k0)//step)
            require(len(classes[cls]) == 2, 'missing product sign')
            for sign,(offset,witness,precision) in zip((-1,1),classes[cls]):
                k = base+step*offset
                P = 1+two*k
                require(0 < k < two and k % 2 == 1, 'wrong Proth form')
                require(pow(witness,(P-1)//2,P) == P-1, 'failed Proth primality certificate')
                require(B <= P <= cap and P % 25 == cls and gcd(P,r) == 1, 'bad P')
                discrepancy = P*P*r**5-q
                require(discrepancy % (16*odd_modulus) == 0, 'joint rational congruence failed')
                require(sign*discrepancy > 0, 'wrong product sign')
                require(abs(discrepancy)*10**precision < q <= abs(discrepancy)*10**(precision+1),
                        'incorrect relative precision')
                precisions.append(precision)
                print(f'P mod 25 = {cls:2}, digits = {len(str(P))}, sign = {sign:+}, relative error < 10^-{precision}')
        require(found == set(classes), 'incorrect square classes')
    require(all_classes == {2,11,14,23} and len(precisions) == 8 and min(precisions) == 113,
            'incorrect coverage or uniform relative precision')
    print('All eight rational controls pass, with uniform relative error below 10^-113.')


if __name__ == '__main__':
    main()
