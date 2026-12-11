"""Replay the 483 squarefree-kernel certificate; --controls-only skips the full search."""
import argparse
from bisect import bisect_right
from functools import lru_cache
import math
import os
import subprocess
import tempfile
from pathlib import Path


A, B = 190958884248, 682642415
LIMIT = 10**17
EXPECTED = (103826177184, 362309208, 21770971, 0, 0)

# Each entry checks the next disjoint interval after LIMIT.
EXTENDED = (
    (5*10**17, (415304643751, 1449240810, 87073304, 0, 0)),
    (10**18,   (519130816691, 1811555652, 108863851, 0, 0)),
    (2*10**18, (1038261636785, 3623087759, 217674887, 0, 0)),
    (3*10**18, (1038261731969, 3623010604, 217675531, 0, 0)),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def small_prime(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))


def direct(q, low, high):
    groups = [[] for _ in range(4)]
    for p in range(3, 350, 2):
        if small_prime(p):
            group = sum(p > bound for bound in (53, 89, 107))
            groups[group].append((p, {q*x*x % p for x in range(1, p)}))
    counts, divisors = [0] * 4, []
    for d in range(low + (5-low) % 8, high + 1, 8):
        for i, group in enumerate(groups):
            if any(d % p not in residues for p, residues in group):
                break
            counts[i] += 1
        else:
            if q % d == 0:
                divisors.append(d)
    return (*counts, len(divisors)), divisors


def run(exe, q, low, high):
    output = subprocess.run([exe, str(low), str(high), str(q)], check=True,
                            text=True, stdout=subprocess.PIPE).stdout.splitlines()
    require(bool(output), 'verifier produced no output')
    fields = output[-1].split()
    require(len(fields) == 8 and fields[0] == 'counts', 'missing count record')
    endpoints = tuple(map(int, fields[1:3]))
    require(endpoints == (low, high), 'wrong verification interval')
    divisors = []
    for line in output[:-1]:
        parts = line.split()
        require(len(parts) == 2 and parts[0] == 'divisor', 'unexpected verifier output')
        divisors.append(int(parts[1]))
    counts = tuple(map(int, fields[3:]))
    require(all(a >= b >= 0 for a, b in zip(counts, counts[1:])), 'inconsistent sieve counts')
    require(counts[-1] == len(divisors), 'inconsistent divisor count')
    return counts, sorted(divisors)


def controls(exe):
    # The order of 5 certifies primality of the large unwrapped control.
    prime = 25237379327714413
    factors = (2, 2, 3, 191, 11317, 116009, 8387)
    require(math.prod(factors) == prime-1 and all(map(small_prime, factors)), 'bad order factors')
    require(pow(5, prime-1, prime) == 1 and all(pow(5, (prime-1)//l, prime) != 1 for l in factors),
            'incorrect multiplicative order')
    semiprime = 1000000009 * 1000000021
    require(all(map(small_prime, (373, 1000000009, 1000000021, 1009))), 'bad planted factor')
    examples = ((373, 1, 1, 373), (prime, 0, prime, prime+200000),
                (semiprime, 1, semiprime-1000000, semiprime+1000000))
    for d, wanted_wrap, low, high in examples:
        q = d * 1009**2
        x = d * pow(B, -1, A) % A
        y = d * pow(A, -1, B) % B
        require(B*x + A*y == d + wanted_wrap*A*B, 'wrong CRT wrap in planted control')
        expected = direct(q, low, high)
        require(expected[1] == [d] and run(exe, q, low, high) == expected, 'planted control mismatch')
    local_only = 373*353**2
    require(run(exe, 373*1009**2, local_only, local_only) == ((1, 1, 1, 1, 0), []),
            'a character survivor was incorrectly treated as an empty intersection')
    print('Both CRT wraps, inclusive endpoints, a semiprime kernel and a nondividing survivor passed.', flush=True)


def count_primitive_ideals(primes, bound):
    """Count primitive ideals supported on the specified split primes."""
    @lru_cache(maxsize=60_000)
    def count(limit, first):
        last = bisect_right(primes, limit, first)
        if last == first:
            return 1
        middle = bisect_right(primes, math.isqrt(limit), first, last)
        # A least prime above sqrt(limit) occurs alone, in either orientation.
        ways = 1 + 2*(last-middle)
        for pos in range(first, middle):
            remaining = limit // primes[pos]
            while remaining:
                ways += 2*count(remaining, pos+1)
                remaining //= primes[pos]
        return ways
    return count(bound, 0)


def class_lower_bound(q, kernel_limit):
    def brute(n, primes):
        ways = 1
        for p in primes:
            if n % p == 0:
                ways *= 2
                while n % p == 0:
                    n //= p
        return ways if n == 1 else 0
    sample = [5, 13, 17, 29]
    require(count_primitive_ideals(sample,1000) == sum(brute(n,sample) for n in range(1,1001)),
            'primitive ideal norm count failed')
    bound = 1_000_000
    sieve = bytearray([1])*(bound+1)
    sieve[:2] = bytes(2)
    for p in range(2,math.isqrt(bound)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1+(bound-p*p)//p)
    primes = [p for p in range(3,bound+1,2) if sieve[p] and pow(-q, (p-1)//2, p) == 1]
    require(len(primes) == 39169, 'wrong split prime count')
    result = count_primitive_ideals(primes, math.isqrt(kernel_limit))
    require(result == {LIMIT: 92809133, 3*10**18: 443044741}[kernel_limit], 'incorrect class bound')
    return result



def main():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument('--controls-only', action='store_true')
    options.add_argument('--portable', action='store_true', help='omit local CPU tuning when compiling')
    options.add_argument('--extended', action='store_true', help='check the disjoint intervals through 3 times 10^18')
    args = options.parse_args()
    q, remainder = divmod(1 + 169*29**966, 50*6358997)
    require(remainder == 0 and len(str(q)) == 1407 and q % 125 == 103, 'incorrect cofactor')
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / 'kernel-mitm'
        flags = ['-std=c++17', '-O3'] + ([] if args.portable else ['-march=native'])
        subprocess.run([os.environ.get('CXX', 'c++'), *flags, str(Path(__file__).with_suffix('.cpp')),
                        '-o', str(exe)], check=True)
        controls(exe)
        if args.controls_only:
            return
        counts, divisors = run(exe, q, 1, LIMIT)
        require(counts == EXPECTED and counts[3:] == (0, 0) and not divisors,
                'full search did not give the verified stage counts and empty character intersection')
        upper = LIMIT
        print(f'Every integer from 1 through {LIMIT} was covered. Stage counts: {counts}.', flush=True)
        if args.extended:
            for high, expected in EXTENDED:
                counts, divisors = run(exe, q, upper+1, high)
                require(counts == expected and not divisors, 'extended interval certificate failed')
                print(f'Interval [{upper+1}, {high}]. Stage counts: {counts}.', flush=True)
                upper = high
        endpoint = math.isqrt(q // (upper+1))
        fifth = math.isqrt(q // (upper+1)**5)
        for power, p in ((1, endpoint), (5, fifth)):
            require(p*p*(upper+1)**power <= q < (p+1)**2*(upper+1)**power, 'incorrect prime endpoint')
        digits = (len(str(endpoint)), len(str(fifth)))
        require(digits == ((694, 658) if args.extended else (695, 661)), 'wrong endpoint digit counts')
        print(f'The unrestricted endpoint has {digits[0]} digits and the fifth-power residual endpoint has {digits[1]}.')
        print(f'Distinct ideal classes in the imaginary quadratic field: at least {class_lower_bound(q,upper)}.')


if __name__ == '__main__':
    main()
