/* Independent interval-sum replay for note 40. Compile as standard C99. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { p = 29, q = 80420113, period = 8 * p, modulus = p * p * p };

static int power_mod(int base, int exponent, int m) {
    int64_t result = 1;
    int64_t x = base % m;
    while (exponent > 0) {
        if (exponent & 1) result = result * x % m;
        x = x * x % m;
        exponent /= 2;
    }
    return (int)result;
}

static int prime(int n) {
    for (int d = 2; d <= n / d; d++) {
        if (n % d == 0) return 0;
    }
    return n >= 2;
}

static int chi8(int n) {
    static const int values[] = {0, 1, 0, -1, 0, -1, 0, 1};
    return values[n % 8];
}

int main(void) {
    const int factors[] = {2, 3, 558473};
    if (!prime(q) || !prime(558473) || q - 1 != 16 * 9 * 558473) return EXIT_FAILURE;
    for (int j = 0; j < 3; j++) {
        if (power_mod(5, (q - 1) / factors[j], q) == 1) return EXIT_FAILURE;
    }

    /* Each power of the primitive root 5 contributes its Legendre symbol. */
    int64_t bins[period] = {0}, prefix[period + 1] = {0};
    int64_t x = 1;
    for (int j = 0; j < q - 1; j++) {
        bins[period * x / q] += (j % 2 == 0) ? 1 : -1;
        x = 5 * x % q;
    }
    for (int j = 0; j < period; j++) prefix[j + 1] = prefix[j] + bins[j];
    if (x != 1 || prefix[period] != 0) return EXIT_FAILURE;

    const int legendre_period = (power_mod(period, (q - 1) / 2, q) == 1) ? 1 : -1;
    int teich[p] = {0};
    for (int j = 1; j < p; j++) teich[j] = power_mod(j, p * p, modulus);
    for (int i = 1; i < p - 1; i += 2) {
        int64_t sum = 0;
        for (int j = 1; j < period; j++) {
            int eta = chi8(j) * power_mod(teich[j % p], i, modulus);
            sum += eta * prefix[period - j];
        }
        int64_t factor = legendre_period * chi8(q) * power_mod(teich[q % p], i, modulus);
        int result = (int)(((sum % modulus) * factor) % modulus);
        if (result < 0) result += modulus;
        printf("%d %d\n", i, result);
    }
    return EXIT_SUCCESS;
}
