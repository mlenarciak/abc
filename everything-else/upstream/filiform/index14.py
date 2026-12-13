"""Exact tower checks for the s^14 interpolation schedule.

Copy next to index_tables.py or run from the public tree as documented.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "widecap"))

from index_tables import Schedule, Q


def main():
    if not __debug__:
        raise SystemExit("Run the checks without -O.")
    row = Schedule("Filiform", 14, 4, Q(20, 3), Q("1.299"),
                   Q("1358954496e24"), Q("1358954500e24"),
                   Q("75.59"), 13, Q("1.034124"), Q("0.259686"), Q("1.9025"),
                   Q("0.180002"), Q("1.059772"), Q("2.243991"), Q("10.14937"),
                   (9846, 46397, 50968), (14, 20, 70, 108, 136, 1039))
    row.audit()
    print(row.label)
    print("  Search indices for d = 11, 16, 64, 101, 128, 1001")
    print(" ", *row.examples)
    print("  Cost between consecutive towers for the listed d and index")
    print(" ", *((d, row.compare_cost(d)) for d in (8, 10, 11, 16, 64, 101, 128)))
    print("  Sharp factors with first witness above the floor at d =", row.test)
    print(" ", *row.sharp)
    print("All rational interval checks passed.")


if __name__ == "__main__":
    main()
