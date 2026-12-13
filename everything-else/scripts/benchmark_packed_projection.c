/* Intersect periodic residue tests on even integers 2,4,...,bound.
   Each input mask is indexed by the value itself modulo its odd modulus. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_MODULI = 128, MAX_PRIME = 1021, GROUP_LIMIT = 500000, BLOCK = 8192 };
typedef struct { unsigned p; unsigned char pass[MAX_PRIME]; } Test;
typedef struct { size_t period; uint64_t *bits; } Group;
static Test tests[MAX_MODULI];
static Group groups[MAX_MODULI];
static uint64_t block[BLOCK];

static Group make_group(int first, int end, size_t period) {
    Group g = {period, malloc(period * sizeof(uint64_t))};
    if (!g.bits) exit(2);
    memset(g.bits, 0xff, period * sizeof(uint64_t));
    for (int i = first; i < end; ++i) {
        unsigned p = tests[i].p;
        uint64_t words[MAX_PRIME] = {0};
        for (unsigned j = 0; j < p; ++j)
            for (unsigned bit = 0; bit < 64; ++bit)
                if (tests[i].pass[(2 * (64 * j + bit + 1)) % p])
                    words[j] |= UINT64_C(1) << bit;
        for (size_t j = 0; j < period; j += p)
            for (unsigned z = 0; z < p; ++z) g.bits[j + z] &= words[z];
    }
    return g;
}

int main(void) {
    uint64_t bound;
    int count;
    if (scanf("%" SCNu64 " %d", &bound, &count) != 2 || count < 1 || count > MAX_MODULI) return 2;
    for (int i = 0; i < count; ++i) {
        char mask[MAX_PRIME + 1];
        if (scanf("%u %1021s", &tests[i].p, mask) != 2) return 2;
        if (tests[i].p < 3 || tests[i].p > MAX_PRIME || strlen(mask) != tests[i].p) return 2;
        for (unsigned j = 0; j < tests[i].p; ++j) {
            if (mask[j] != '0' && mask[j] != '1') return 2;
            tests[i].pass[j] = mask[j] == '1';
        }
    }
    int packed = count < 17 ? count : 17;
    int ngroups = 0;
    for (int first = 0; first < packed;) {
        size_t period = 1;
        int end = first;
        while (end < packed && period <= GROUP_LIMIT / tests[end].p)
            period *= tests[end++].p;
        groups[ngroups++] = make_group(first, end, period);
        first = end;
    }
    uint64_t n = bound / 2, nwords = (n + 63) / 64;
    for (uint64_t at = 0; at < nwords; at += BLOCK) {
        size_t len = nwords - at < BLOCK ? (size_t)(nwords - at) : BLOCK;
        memset(block, 0xff, len * sizeof(uint64_t));
        for (int i = 0; i < ngroups; ++i) {
            Group g = groups[i];
            size_t pos = at % g.period;
            for (size_t j = 0; j < len;) {
                size_t run = g.period - pos;
                if (run > len - j) run = len - j;
                for (size_t z = 0; z < run; ++z) block[j + z] &= g.bits[pos + z];
                j += run;
                pos = 0;
            }
        }
        for (size_t j = 0; j < len; ++j) {
            uint64_t word = block[j];
            while (word) {
                unsigned bit = (unsigned)__builtin_ctzll(word);
                uint64_t value = 2 * (64 * (at + j) + bit + 1);
                word &= word - 1;
                if (value > bound) break;
                int i = packed;
                while (i < count && tests[i].pass[value % tests[i].p]) ++i;
                if (i == count) printf("%" PRIu64 "\n", value);
            }
        }
    }
    for (int i = 0; i < ngroups; ++i) free(groups[i].bits);
    return 0;
}
