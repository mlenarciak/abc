"""Reproduce the exact rectangle certificate for Note 97 and its sharpness test."""
from fractions import Fraction as F
from pathlib import Path

HALF = F(1, 2)
SCALE = 405059054400


def intervals(bound):
    for d in range(1, bound + 1):
        radius = (F(1, 4) - F(d, 160)) / d
        for i in range(d // 2 + 1):
            yield F(i, d) - radius, F(i, d) + radius, d, i


def greedy():
    """Grow one vertical strip as far right as possible, then climb within it."""
    choices = list(intervals(29))
    x = F(0)
    while x < HALF:
        active = {d: (b, i) for a, b, d, i in choices if a <= x < b}
        endpoints = {min(b, HALF) for b, _ in active.values()}
        for right in sorted(endpoints, reverse=True):
            indices = {d: i for d, (b, i) in active.items() if right <= b}
            y = F(0)
            tiles = []
            while y < HALF:
                moves = [(b, -d, j) for a, b, d, j in choices
                         if d in indices and a <= y < b]
                if not moves:
                    break
                b, nd, j = max(moves)
                y = min(b, HALF)
                tiles.append((y, -nd, indices[-nd], j))
            else:
                x = right
                yield right, tiles
                break
        else:
            raise AssertionError(f"uncovered at {x}")


def encode(x):
    y = x * SCALE
    assert y.denominator == 1
    return y.numerator


def certificate(strips):
    x = F(0)
    rows = []
    for right, tiles in strips:
        assert x < right <= HALF
        y = F(0)
        data = []
        for top, d, i, j in tiles:
            assert y < top <= HALF and 1 <= d <= 29
            for z, k in ((x, i), (right, i), (y, j), (top, j)):
                assert 160 * abs(d * z - k) + d <= 40
            data.append(f"({encode(top)},{d},{i},{j})")
            y = top
        assert y == HALF
        lines = [", ".join(data[k:k + 3]) for k in range(0, len(data), 3)]
        rows.append("  (" + str(encode(right)) + ", [\n    " + ",\n    ".join(lines) + "])")
        x = right
    assert x == HALF
    return "private def data : List Strip := [\n" + ",\n".join(rows) + "\n]"


def residual(t):
    return min(t % 480, -t % 480)


def main():
    strips = list(greedy())
    src = Path(__file__).resolve().parents[1] / "lean" / "TwoCoordinateCover.lean"
    if not src.is_file():
        src = Path(__file__).with_name(src.name)
    s = src.read_text()
    assert s.count(certificate(strips)) == 1
    assert f"private def L : ℕ := {SCALE}" in s
    costs = {d: max(residual(117 * d), residual(47 * d)) + 3 * d
             for d in range(1, 41)}
    assert min(costs.values()) == 120
    print(f"{len(strips)} strips, {sum(len(ys) for _, ys in strips)} rectangles match Lean.")
    print("Sharpness at (39/160,47/480), equality for d =",
          [d for d, c in costs.items() if c == 120])


if __name__ == "__main__":
    main()
