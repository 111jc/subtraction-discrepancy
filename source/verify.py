"""Independent finite checks for the cumulative subtraction manuscript (Python 3)."""

from itertools import combinations
from math import gcd


def outcomes(moves, limit):
    """Bottom-up induction using pure-Python tuple ordering, indexed by (mover, other)."""
    profiles = [(f, g) for f in (False, True) for g in (False, True)]
    values = {profile: [] for profile in profiles}
    scores = []
    residues = []
    for heap in range(limit + 1):
        legal = [s for s in moves if s <= heap]
        if not legal:
            for history in values.values():
                history.append((0, 0))
            scores.append(0)
            residues.append(1 << heap)
            continue
        terminal_mask = 0
        for s in legal:
            terminal_mask |= residues[heap - s]
        residues.append(terminal_mask)
        scores.append(max(s - scores[heap - s] for s in legal))
        for f, g in profiles:
            offers = []
            for s in legal:
                other, own = values[g, f][heap - s]
                offers.append((s + own, other))
            best = max(offers) if f else max(offers, key=lambda p: (p[0], -p[1]))
            values[f, g].append(best)
    return values, scores, residues


def check_small_sets(max_move=12, limit=96):
    count = 0
    for size in range(1, max_move + 1):
        for moves in combinations(range(1, max_move + 1), size):
            values, scores, residues = outcomes(moves, limit)
            for n, mask in enumerate(residues):
                lo = (mask & -mask).bit_length() - 1
                hi = mask.bit_length() - 1
                pairs = [history[n] for history in values.values()]
                for coordinates in zip(*pairs):
                    diameter = max(coordinates) - min(coordinates)
                    assert diameter <= min(hi - lo, moves[0] - gcd(*moves)), (moves, n)
                for x, y in pairs:
                    r = n - x - y
                    assert r >= 0 and (mask >> r) & 1, (moves, n, r)
                    assert abs(x - y - scores[n]) <= hi - r, (moves, n, x, y)
            count += 1
    print(f"All {count} nonempty move sets in 1..{max_move}, heaps 0..{limit}: "
          f"{count * (limit + 1)} set/heap pairs; four conventions.")


def predicted(a, b, n, friendly):
    c = a + b
    if n < c:
        return max((s for s in (0, a, b) if s <= n)), 0
    if n < 2 * c:
        return c, predicted(a, b, n - c, friendly)[0]
    t = n - 2 * c
    for upper, own in ((b-a, c), (a, 2*b), (b, c+a), (2*b-a, c+b)):
        if t < upper:
            return own, c
    return c+b, (2*b if friendly else c)


def check_strip(largest_a=40):
    families = heaps = 0
    for a in range(2, largest_a + 1):
        for b in range(a + 1, 2*a):
            c = a+b
            limit = 3*c-1
            values, scores, _ = outcomes((a, b, c), limit + 1)
            for (f, _g), history in values.items():
                for n, pair in enumerate(history[:-1]):
                    assert pair == predicted(a, b, n, f), (a, b, n, f, pair)
                assert history[3*c] == (2*c, c), (a, b, 3*c)
            if b == 2*a-1:
                assert scores[a+4*b] == b
            families += 1
            heaps += limit+1
    print(f"Additive table for 2 <= a <= {largest_a}, a < b < 2a: "
          f"{families} families, {heaps} set/heap pairs plus {families} right endpoints; four conventions.")


if __name__ == "__main__":
    check_small_sets()
    check_strip()
    moves = (4, 7, 11)
    n = 32
    values, scores, _ = outcomes(moves, n)
    print(f"Example S={moves}, h={n}: FvF={values[True, True][n]}, "
          f"AvA={values[False, False][n]}, zero-sum={scores[n]}.")
