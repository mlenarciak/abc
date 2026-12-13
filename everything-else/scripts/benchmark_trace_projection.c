/* Independent C17 replay of the whole-progression sieve in Note 63.
   cc -std=c17 -O3 scripts/benchmark_trace_projection.c -o /tmp/trace-projection
   /tmp/trace-projection
*/
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { period = 105, bound = 135270438 };
static const int small[] = {
    3, 5, 7, 17, 29, 193, 257, 421, 641, 13, 11, 31, 37, 41, 43, 61, 67, 71,
    97, 113, 181, 211, 241, 271, 281, 313, 337, 401, 449, 541, 577, 673, 769,
    1061, 2017
};
static const int large[] = {
    2161, 2521, 2689, 3361, 4481, 6637, 7681, 7937, 9001, 9601, 10753, 12097,
    13441, 14071, 15121, 17921, 22111, 26209, 26881, 57601, 68993
};
enum { small_count = sizeof small / sizeof *small, large_count = sizeof large / sizeof *large };

typedef struct { uint64_t word[2]; } Classes;
typedef struct { int index, coordinate; } Candidate;

static int power_mod(uint64_t a, int e, int p) {
    uint64_t value = 1;
    for (; e; e /= 2) {
        if (e % 2) value = value*a % p;
        a = a*a % p;
    }
    return (int)value;
}

static void check_modulus(int p) {
    for (int d = 2; d*d <= p; ++d) assert(p % d != 0);
    assert(p == 29 || power_mod(29, 256*period, p) == 1);
}

/* Horner evaluation of A*T in A²F⁴ from Note 62, with T(0,R)=R. */
static int trace_mod(int a, int r, int p, int inverse_a) {
    if (a == 0) return r;
    uint64_t f = (1 + (uint64_t)a*r) % p;
    uint64_t f2 = f*f % p, f3 = f*f2 % p, f4 = f2*f2 % p;
    uint64_t a2 = (uint64_t)a*a % p, step = a2*f4 % p;
    uint64_t value = (step + 5*f + 4) % p;
    value = (value*step + 10*f2 + 11*f + 6) % p;
    value = (value*step + 10*f3 + 9*f2 + 7*f + 4) % p;
    value = (value*step + 5*f4 + f3 + f2 + f + 1) % p;
    return (int)(((value*a2 + f + p - 1) % p)*inverse_a % p);
}

static void build_table(Classes *table[2][small_count]) {
    for (int i = 0; i < small_count; ++i) {
        int p = small[i];
        check_modulus(p);
        Classes *targets = calloc((size_t)p, sizeof *targets);
        assert(targets);
        for (int j = 0; j < period; ++j) {
            int t = 26*power_mod(29, 227+256*j, p) % p;
            targets[t].word[j/64] |= UINT64_C(1) << (j%64);
        }
        for (int axis = 0; axis < 2; ++axis) {
            table[axis][i] = calloc((size_t)p, sizeof(Classes));
            assert(table[axis][i]);
        }
        for (int a = 0; a < p; ++a) {
            int inv = power_mod(a, p-2, p);
            for (int r = 0; r < p; ++r) {
                Classes allowed = targets[trace_mod(a, r, p, inv)];
                for (int k = 0; k < 2; ++k) {
                    table[0][i][a].word[k] |= allowed.word[k];
                    table[1][i][r].word[k] |= allowed.word[k];
                }
            }
        }
        free(targets);
    }
}

static int filter_prime(int axis, int p, Candidate *hits, int count) {
    check_modulus(p);
    int *inverse = calloc((size_t)p, sizeof *inverse);
    assert(inverse);
    inverse[1] = 1;
    for (int a = 2; a < p; ++a)
        inverse[a] = (int)(p - (uint64_t)(p/a)*inverse[p%a] % p);
    int targets[period];
    for (int j = 0; j < period; ++j)
        targets[j] = 26*power_mod(29, 227+256*j, p) % p;
    int kept = 0;
    for (int i = 0; i < count; ++i) {
        int n = hits[i].coordinate % p;
        for (int m = 0; m < p; ++m) {
            int a = axis == 0 ? n : m;
            int r = axis == 0 ? m : n;
            if (trace_mod(a, r, p, inverse[a]) == targets[hits[i].index]) {
                hits[kept++] = hits[i];
                break;
            }
        }
    }
    free(inverse);
    return kept;
}

static void check_axis(int axis, Classes *const table[small_count]) {
    enum { capacity = 5000 };
    Candidate hits[capacity];
    int count = 0;
    for (int n = 2; n <= bound; n += 2) {
        Classes possible = {{UINT64_MAX, (UINT64_C(1) << (period-64)) - 1}};
        for (int i = 0; i < small_count && (possible.word[0] | possible.word[1]); ++i) {
            Classes allowed = table[i][n % small[i]];
            possible.word[0] &= allowed.word[0];
            possible.word[1] &= allowed.word[1];
        }
        if (possible.word[0] | possible.word[1]) {
            for (int j = 0; j < period; ++j) {
                if (possible.word[j/64] & (UINT64_C(1) << (j%64))) {
                    assert(count < capacity);
                    hits[count++] = (Candidate){j, n};
                }
            }
        }
    }
    int initial = count, last = 0;
    assert(count == (axis == 0 ? 3447 : 2043));
    for (int i = 0; i < large_count && count; ++i) {
        last = large[i];
        count = filter_prime(axis, last, hits, count);
    }
    assert(count == 0 && last == (axis == 0 ? 68993 : 22111));
    printf("%c: %d pairs after 35 primes, %d after modulus %d.\n",
           axis == 0 ? 'A' : 'R', initial, count, last);
}

int main(void) {
    Classes *table[2][small_count];
    build_table(table);
    for (int axis = 0; axis < 2; ++axis) {
        check_axis(axis, table[axis]);
        for (int i = 0; i < small_count; ++i) free(table[axis][i]);
    }
    return 0;
}
