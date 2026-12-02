"""Independent audit. Player identities are fixed in both payoff coordinates.

Only the Python standard library is used. Run without -O to retain assertions.
"""

from itertools import combinations, product
from math import gcd


def after_payment(pair, player, move):
    if player == 0:
        return pair[0] + move, pair[1]
    return pair[0], pair[1] + move


def admissible(offers, player):
    # For every unchosen move we can independently prescribe the continuation
    # with smallest own payoff. A proposed option must match or beat each such
    # minimum. Its own branch's minimum cannot exceed the proposed payoff.
    threshold = max(min(p[player] for p in group) for group in offers)
    return {p for group in offers for p in group if p[player] >= threshold}


def cartesian_check(offers, player):
    # Direct definition, with no threshold shortcut: select one continuation
    # in every child and collect every maximizer for every such tuple.
    answer = set()
    for choices in product(*offers):
        best = max(p[player] for p in choices)
        answer.update(p for p in choices if p[player] == best)
    return answer


def check_all_sets(max_move=12, limit=128):
    roots = direct_roots = multiple = max_count = 0
    for size in range(1, max_move + 1):
        for moves in combinations(range(1, max_move + 1), size):
            m = moves[0]
            divisor = gcd(*moves)
            possible = [[], []]
            minimax = [[], []]
            # A legal complete play has remainder r iff 0 <= r < m and the
            # amount n-r is a nonnegative sum of moves.
            representable = [True] + [False] * limit
            for n in range(limit + 1):
                legal = [s for s in moves if s <= n]
                if n:
                    representable[n] = any(representable[n-s] for s in legal)
                residues = {r for r in range(min(n+1, m)) if representable[n-r]}
                upper = max(residues)
                direct = max(moves) <= 6 and n <= 24
                for player in (0, 1):
                    other = 1-player
                    if legal:
                        offers = [
                            {after_payment(p, player, s) for p in possible[other][n-s]}
                            for s in legal
                        ]
                        outcomes = admissible(offers, player)
                        if direct:
                            assert outcomes == cartesian_check(offers, player), (moves, n, player)
                        score = (max(s + minimax[other][n-s] for s in legal) if player == 0
                                 else min(-s + minimax[other][n-s] for s in legal))
                    else:
                        outcomes = {(0, 0)}
                        score = 0
                    possible[player].append(outcomes)
                    minimax[player].append(score)
                    for coordinate in (0, 1):
                        values = [p[coordinate] for p in outcomes]
                        assert max(values)-min(values) <= upper-min(residues) <= m-divisor
                    assert min(p[0] for p in outcomes)+min(p[1] for p in outcomes) >= n-upper
                    for x, y in outcomes:
                        r = n-x-y
                        assert r in residues and abs(x-y-score) <= upper-r, (moves, n, x, y)
                assert possible[1][n] == {(y, x) for x, y in possible[0][n]}
                assert minimax[0][n] == -minimax[1][n]
                roots += 1
                direct_roots += direct
                multiple += len(possible[0][n]) > 1
                max_count = max(max_count, len(possible[0][n]))
    print(f"Full outcome correspondence: {roots} move-set/heap pairs, both player identities.")
    print(f"Direct Cartesian definition checked at {direct_roots} of those roots.")
    print(f"{multiple} roots have multiple equilibrium payoffs; largest correspondence has {max_count}.")


def fixed_conventions(moves, limit, friendly):
    # The convention belongs to a permanent player, not to a turn.
    table = [[], []]
    for n in range(limit+1):
        for player in (0, 1):
            offers = [after_payment(table[1-player][n-s], player, s) for s in moves if s <= n]
            if not offers:
                table[player].append((0, 0))
                continue
            best = max(p[player] for p in offers)
            tied = [p for p in offers if p[player] == best]
            chosen = (max if friendly[player] else min)(tied, key=lambda p: p[1-player])
            table[player].append(chosen)
    return table[0]


def check_strip_edges():
    tested = [(4, 7), (53, 54), (64, 100), (85, 169), (144, 216),
              (997, 998), (997, 1495), (997, 1993), (1000, 1500), (1000, 1999)]
    total = 0
    for a, b in tested:
        c = a+b
        h0 = a+4*b
        moves = (a, b, c)
        outputs = {(f, g): fixed_conventions(moves, 3*c, (f, g))
                   for f, g in product((False, True), repeat=2)}
        for n in range(3*c+1):
            rows = {profile: values[n] for profile, values in outputs.items()}
            if n < h0:
                assert len(set(rows.values())) == 1, (a, b, n)
            elif n < 3*c:
                for (f, _), p in rows.items():
                    assert p == (a+2*b, 2*b if f else c), (a, b, n, f)
            else:
                assert set(rows.values()) == {(2*c, c)}
            total += 1
        if (a, b) == (4, 7):
            for n in (h0-1, h0, 3*c):
                print(f"S={moves}, h={n}, FF={outputs[True,True][n]}, AA={outputs[False,False][n]}")
    print(f"Endpoint regressions: {len(tested)} parameter pairs, {total} move-set/heap pairs.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the audit with assertions enabled.")
    check_all_sets()
    check_strip_edges()
