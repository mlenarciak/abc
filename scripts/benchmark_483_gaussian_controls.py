#!/usr/bin/env python3
"""Verify four Gaussian prime models for the exponent-483 cofactor using Python and PARI/GP."""
from math import gcd, isqrt, lcm
import os
import subprocess


RESIDUAL_PRIME = 193885960850977029560926254788604296226826213385183096351172295626917
BETA = (2464513689003468524169373945259551, 13704456688526238119957244718527146)
GAUSSIAN_MODULUS = 42_978_000

# For each norm class, the first two integers are the real and imaginary
# coordinate residues modulo lcm(1,...,349). Each following triple gives
# the two coordinate offsets and the exact decimal relative-error exponent.
MODELS = {
    2: (
        1952177608695166366698848421917744793656073577560759692107347084569160991832482880184119688817552863700253150153148389868970928665644584428891011441669,
        6281816486390681269133816686311964047049258113296343767791247779553208689640633818560248194635100101676474868856438716815843971530708385659408701271304,
        ((3, -1, 114), (5, 1, 114)),
    ),
    23: (
        6216001048800867575714860906197641753702637192189968210948593647718807424531262867702628647374026091687898999771412838358658660707312207281003374561797,
        5506575860916917412949087143715619145222610183363760400729202949889636610968128366284155656715741332951448350744026998908628020250405181504479180704008,
        ((36, -2, 114), (33, 1, 115)),
    ),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def norm(z):
    return z[0]**2 + z[1]**2


def primary(z):
    return z[1] % 2 == 0 and sum(z) % 4 == 1


def multiply(z, w, modulus):
    x, y = z
    a, b = w
    return ((x*a-y*b) % modulus, (x*b+y*a) % modulus)


def moving_quartic(z):
    # The image of i modulo the Gaussian prime x+iy is -x/y modulo its norm.
    x, y = z
    p = norm(z)
    i = -x * pow(y, -1, p) % p
    require((i*i+1) % p == 0 and p % 4 == 1, 'invalid Gaussian embedding')
    return pow(13*29**3, (p-1)//4, p) == pow(-i, (p-1)//4, p)


def prove_primes(integers):
    # Regenerate ECPP certificates, bind each certificate to the claimed
    # integer and validate it. GP may continue after a parser error, so
    # require every expected success record in addition to its exit status.
    numbers = ','.join(map(str, integers))
    gp = f'''primes_to_prove = [{numbers}];
verify(n) = {{ my(c=primecert(n)); if(type(c)!="t_VEC" || c[1][1]!=n || !primecertisvalid(c), error("invalid ECPP certificate")) }};
iferr(for(j=1,#primes_to_prove,verify(primes_to_prove[j]);print("ECPP ",j)),err,print(err);quit(1));
'''
    result = subprocess.run([os.environ.get('GP', 'gp'), '-fq', '-s', '256M'],
                            input=gp, text=True, capture_output=True, check=True)
    require(not result.stderr.strip() and
            result.stdout.splitlines() == [f'ECPP {i}' for i in range(1,len(integers)+1)],
            'missing ECPP certificate verification')


def main():
    u = 13*29**483
    known, gamma = 50*6358997, (17261,4473)
    q, remainder = divmod(u*u+1, known)
    require(remainder == 0 and norm(gamma) == known, 'incorrect cofactor')
    real, left = divmod(gamma[0]*u + gamma[1], known)
    imag, right = divmod(gamma[0] - gamma[1]*u, known)
    require(left == right == 0 and norm((real,imag)) == q and primary((real,imag)),
            'incorrect Gaussian cofactor')
    r = RESIDUAL_PRIME
    require(norm(BETA) == r and primary(BETA) and moving_quartic(BETA), 'incorrect beta')
    lower = isqrt(isqrt(29**1449))+1
    cutoff = 3*10**18
    upper = isqrt(q//(cutoff+1)**5)
    require(r > cutoff and lower**2*r**5 <= q and r % 16 == 5, 'residual prime outside its window')
    target = isqrt(q//r**5)
    modulus = lcm(*range(1,350))
    require(GAUSSIAN_MODULUS == 16*125*3*13*19*29, 'incorrect Gaussian modulus')
    for ell in range(3,350,2):
        if all(ell % d for d in range(2,isqrt(ell)+1)):
            require(pow(q*r,(ell-1)//2,ell) == 1, 'kernel character mismatch')
    square = multiply(BETA, BETA, GAUSSIAN_MODULUS)
    fourth = multiply(square, square, GAUSSIAN_MODULUS)
    fifth = multiply(fourth, BETA, GAUSSIAN_MODULUS)
    results = []
    for cls, (a, b, pairs) in MODELS.items():
        require(0 <= a < modulus and 0 <= b < modulus and len(pairs) == 2, 'invalid model data')
        x0 = a+modulus*((isqrt(target//2)-a)//modulus)
        for sign, (dx, dy, precision) in zip((-1,1), pairs):
            x = x0+dx*modulus
            y0 = b+modulus*((isqrt(target-x*x)-b)//modulus)
            alpha = (x, y0+dy*modulus)
            p = norm(alpha)
            require(primary(alpha) and moving_quartic(alpha), 'incorrect alpha')
            require(p % 25 == cls and p % 16 == 9 and gcd(p,r) == 1 and lower <= p <= upper
                    and len(str(p)) == 533, 'norm class or size mismatch')
            local = multiply(multiply(alpha,alpha,GAUSSIAN_MODULUS), fifth, GAUSSIAN_MODULUS)
            require(local == (real % GAUSSIAN_MODULUS, imag % GAUSSIAN_MODULUS), 'Gaussian cofactor mismatch')
            require(multiply(gamma,local,GAUSSIAN_MODULUS) == (u % GAUSSIAN_MODULUS, 1), 'Gaussian trace mismatch')
            delta = p*p*r**5-q
            require(sign*delta > 0 and delta % modulus == 0, 'incorrect norm congruence or product sign')
            require(abs(delta)*10**precision < q <= abs(delta)*10**(precision+1), 'incorrect precision')
            results.append((cls, sign, precision, p))
    require({c for c,_,_,_ in results} == {2,23} and len({p for _,_,_,p in results}) == 4,
            'missing classes or repeated primes')
    prove_primes([r] + [p for _,_,_,p in results])
    for cls, sign, precision, _ in results:
        print(f'P mod 25 = {cls:2}, product sign = {sign:+}, relative error below 10^-{precision}')
    print('Five ECPP certificates, both quartic laws and all four joint congruences passed.')


if __name__ == '__main__':
    main()
