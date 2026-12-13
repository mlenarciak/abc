#!/usr/bin/env python3
"""Verify the order-four character, its square, and the 168-to-84 square-kernel restriction."""
from math import gcd, isqrt
import os
import subprocess


M = 16*13*29
COUNTEREXAMPLE = 542027999949980504959169125200886308970399187887604339979286828939877


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Values are the exponents of i. Each table lists residues for exponent 0,1,2,3.
# At 16 each listed positive residue and its negative have the same value.
TABLES = (
    (16, ((1,15),(5,11),(9,7),(13,3))),
    (13, ((1,3,9),(2,6,5),(4,12,10),(8,11,7))),
    (29, ((1,16,24,7,25,23,20),(2,3,19,14,21,17,11),
          (4,6,9,28,13,5,22),(8,12,18,27,26,10,15))),
)


def make_local_character(modulus, rows):
    table = {x:j for j,row in enumerate(rows) for x in row}
    units = {x for x in range(modulus) if gcd(x,modulus) == 1}
    require(set(table) == units and len(units) == sum(map(len,rows)), 'local table coverage failed')
    for a in units:
        for b in units:
            require(table[a*b%modulus] == (table[a]+table[b])%4, 'local character is not multiplicative')
    return table


def jacobi(a,n):
    require(n > 0 and n%2 == 1, 'bad Jacobi denominator')
    sign = 1
    a %= n
    while a:
        while a%2 == 0:
            a //= 2
            if n%8 in (3,5):
                sign = -sign
        if a%4 == n%4 == 3:
            sign = -sign
        a,n = n%a,a
    return sign if n == 1 else 0


def main():
    u = 13*29**483
    q, remainder = divmod(u*u+1, 50*6358997)
    require(remainder == 0 and gcd(q,M) == 1, 'bad cofactor')
    chars = [(m,make_local_character(m,rows)) for m,rows in TABLES]
    def exponent(x):
        return sum(table[x%m] for m,table in chars)%4
    units = [n for n in range(1,M) if gcd(n,M)==1]
    require(len(units) == 2688 and all((-1)**exponent(n) == jacobi(754,n) for n in units),
            'incorrect quadratic character square')
    require(q%M == 3813 and exponent(q) == 0, 'incorrect character of Q')
    old = [n for n in units if n%8==5 and jacobi(n,13)==jacobi(q,13) and jacobi(n,29)==jacobi(q,29)]
    new = [n for n in old if exponent(n) == exponent(q)]
    require((len(old),len(new)) == (168,84), 'incorrect kernel class count')
    require((sum(n%16==5 for n in old),sum(n%16==5 for n in new)) == (84,42), 'incorrect fixed-16 count')
    r = COUNTEREXAMPLE
    receipt = subprocess.run([os.environ.get('GP','gp'),'-fq','-s','64M'], text=True, stdout=subprocess.PIPE, check=True,
        input=f'c=primecert({r});if(type(c)!="t_VEC" || c[1][1]!={r} || !primecertisvalid(c),quit(1));print("valid");\n')
    require(receipt.stdout.splitlines()==['valid'], 'counterexample prime certificate failed')
    require(r > 3*10**18 and r%16 == 5 and r%M == 2421 and exponent(r) == 2, 'counterexample data mismatch')
    require((isqrt(isqrt(29**1449))+1)**2 * r**5 <= q, 'counterexample is above the fifth-power window')
    for ell in range(3,350,2):
        if all(ell%d for d in range(2,isqrt(ell)+1)):
            require(jacobi(r,ell)==jacobi(q,ell)!=0, 'an earlier kernel condition already fails')
    require(gcd(483,r-1)==1 and pow(13,(r-1)//gcd(483,r-1),r)==1, 'moving condition already fails')
    print('The quartic character squares to (754/n) on all 2688 units modulo 6032.')
    print('168 old residue classes reduce to 84, including 42 of the 84 classes with c = 5 mod 16.')
    print('The certified 69-digit control passes all old kernel characters through 349 and fails the quartic lift.')


if __name__ == '__main__':
    main()
