#!/usr/bin/env python3
"""Check the moving seventh-power exclusions at 483 and a genuine trace-prime control."""
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import runpy
from benchmark_483_gaussian_controls import prove_primes
from benchmark_483_joint_power_models import main as check_replacements


R1 = 193885960850977029560926254788604296226826213385183096351172295626917
R2 = 669926630438408832145117700490377875131527831982677327473052823562853
CHI = {
    R1: (163895962386002418912598743823847209088661027705753742715408351778369,
         122158331799027653509070662111377804739746694695904150757171578326870),
    R2: (11552386645086654211758194678365424501159667499202168727556045917447,
         123749775170796746597364666920671376733362884569271715355823598526286),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_model_records(directory):
    rational = runpy.run_path(str(directory/'benchmark_483_prime_models.py'))['MODELS']
    gaussian = runpy.run_path(str(directory/'benchmark_483_gaussian_controls.py'))
    require(set(rational) == set(CHI) and gaussian['RESIDUAL_PRIME'] == R1, 'model residuals changed')
    require(set(rational[R1]) == {2,23} and set(rational[R2]) == {11,14}, 'rational classes changed')
    rational_count = sum(len(pairs) for classes in rational.values() for pairs in classes.values())
    gaussian_count = sum(len(row[2]) for row in gaussian['MODELS'].values())
    require((rational_count,gaussian_count) == (8,4), 'incorrect count of published controls')
    print('All eight rational and all four combined Gaussian model records have a rejected residual.')


def main():
    u = 13*29**483
    f = u*u+1
    q, remainder = divmod(f,50*6358997)
    require(remainder == 0 and 483 == 3*7*23 and pow(-13*29**482,483,f) == 13,
            'incorrect global power certificate')
    prove_primes([R1,R2])
    small_primes = [l for l in range(3,350,2) if all(l%d for d in range(2,isqrt(l)+1))]
    for r, (given13,given29) in CHI.items():
        require(r%16 == 5 and all(pow(q*r,(l-1)//2,l) == 1 for l in small_primes), 'old characters failed')
        require(gcd(483,r-1) == 7, 'unexpected group order')
        c13, c29 = (pow(a,(r-1)//7,r) for a in (13,29))
        require((c13,c29) == (given13,given29) and c13 != 1 and c29 != 1, 'incorrect seventh symbols')
        require([b for b in range(7) if c13*pow(c29,b,r)%r == 1] == [1], 'wrong trace-exponent class')
        print(f'r = {r}, nontrivial seventh symbols restrict b to 1 modulo 7.')
    actual = 6358997
    require(all(actual%d for d in range(2,isqrt(actual)+1)) and gcd(actual-1,483) == 7,
            'bad positive-control prime')
    require(f%actual == 0 and f%(actual*actual) != 0 and pow(13,(actual-1)//7,actual) == 1,
            'positive actual-row control failed')
    # The primary Gaussian prime -281+2506i above the actual row prime divides u+i.
    x,y = -281,2506
    image_i = -x*pow(y,-1,actual)%actual
    require(x*x+y*y == actual and y%2==0 and (x+y)%4==1 and image_i==3869701,
            'incorrect Gaussian orientation at the genuine prime')
    require((u+image_i)%actual==0 and pow(13*29**3,(actual-1)//4,actual)==pow(-image_i,(actual-1)//4,actual),
            'the genuine oriented Gaussian quartic control failed')
    require({q*x*x%7 for x in range(1,7)} == {1,2,4} and q%3 == 2 and pow(q,11,23) == 22,
            'unexpected kernel-character projection')
    require(Fraction(2,3) + Fraction(1,3*7) == Fraction(5,7), 'incorrect relative density')
    check_model_records(Path(__file__).resolve().parent)
    check_replacements()
    print('13 is a 483rd power modulo the actual full F. The known row prime 6358997 passes the seventh-power test.')


if __name__ == '__main__':
    main()
