"""Cross-check weighted Bonferroni for repeated finite subsets and signed weights."""

from itertools import product
from math import comb

universe = range(3)
cases = 0
for n in range(5):
    for sets in product(range(8), repeat=n):
        multiplicities = [sum((s >> a) & 1 for s in sets) for a in universe]
        for weights in [(1, 1, 1), (0, 3, 5), (2, -3, 11)]:
            union = sum(w for w, m in zip(weights, multiplicities) if m)
            totals = [0] * (n + 2)
            for mask in range(1, 1 << n):
                inter = 7
                for i, s in enumerate(sets):
                    if mask & (1 << i):
                        inter &= s
                totals[mask.bit_count()] += sum(weights[a] for a in universe if inter & (1 << a))
            partial = 0
            for k, subtotal in enumerate(totals):
                partial += (1 if k % 2 else -1) * subtotal
                signed = (-1) ** k * (union - partial)
                formula = sum(w * comb(m - 1, k) for w, m in zip(weights, multiplicities) if m)
                assert signed == formula
                if min(weights) >= 0:
                    assert signed >= 0
                cases += 1
print(cases, "exact checks passed")
