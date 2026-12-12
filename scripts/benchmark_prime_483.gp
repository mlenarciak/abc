\\ Partial factorization, divisor bounds and recurrence of primes at exponent 483.
\\ Run from the repository root with gp -fq scripts/benchmark_prime_483.gp.
check(ok, label) = if(!ok, print("FAIL ",label); quit(1));

N = 1 + 169*29^966;
C = 2*5^2*6358997;
R = N/C;
M = 29^1449;
L = sqrtnint(M,4) + 1;
K = R\L^2;
B = 10^9;

check(isprime(6358997), "small factor primality");
check(factor(N,B) == [2,1;5,2;6358997,1;R,1], "complete bounded division");
check(gcd(C,R) == 1, "small factor valuations");
if(getenv("ABC_483_EXTENDED_TRIAL")=="1", check(factor(R,10^10)==Mat([R,1]), "complete trial division through 10^10"); print("The 1407-digit cofactor has no prime divisor through 10^10."));
check(lift(Mod(2,R)^(R-1)) % 1000003 == 400376, "Fermat certificate");
check(R % 24 == 5 && R % 5 == 3 && R % 13 == 4 && R % 29 == 14, "cofactor squareclass");
check(kronecker(R,13) == 1 && kronecker(R,29) == -1, "quadratic symbols");
check((L-1)^4 < M && M < L^4, "lower prime threshold");
check(K*L^2 <= R && R < (K+1)*L^2 && K < L, "factor gap");
check((B+1)^38 <= K && K < (B+1)^39, "prime multiplicity");

q = 6358997;
d = 227107;
check(isprime(11953) && d == 19*11953, "order factorization");
check(znorder(Mod(29^2,q)) == d, "primitive prime at exponent 483");
check(znorder(Mod(29^2,q^2)) == d*q, "prime square order");
h = (lift(Mod(29,q^2)^(512*d))-1)/q;
t = lift(Mod(N/q,q)/Mod(h,q));
j = 1+d*t;
b = 227+256*j;
check(j == 410544957613 && b == 105099509149155, "first square index");
check(lift(1+169*Mod(29,q^3)^(2*b)) == 2428459*q^2, "exact square valuation");

D = lcm(vector(483,i,i));
check(gcd(lift(Mod(29,N\2)^(2*D))-1,N\2) == 25, "full primitive divisor sieve");
B1 = 400000;
P = primes([2,B1]);
E = vecprod(vector(#P,i,P[i]^logint(B1,P[i])));
check(gcd(lift(Mod(29,R)^(512*E))-1,R) == 1, "isolated cofactor in the progression");
check(znorder(Mod(29^2,25))==5 && vector(5,i,(1+169*Mod(29,25)^(2*(227+256*(i-1))))==0)==[0,1,0,0,0], "5-part on the progression");
check(gcd(N,lift(1+169*Mod(29,N)^(2*(227+256*(1+d)))))==10*q,"first return gcd");

check(#digits(L)==530 && #digits(K)==347, "reported decimal sizes");
print("Trial division through 10^9 gives 2, 5 and 6358997; the 1407-digit quotient is composite.");
print("All odd primes of the row apart from 5 first appear at exponent 483.");
print("The residual cofactor is coprime to every other row with progression index 0 through 400001.");
print("At 6358997 the first benchmark square occurs at progression index ",j," with exact valuation two.");
