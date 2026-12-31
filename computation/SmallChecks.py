"""Check model labels, subline intersections, character sums and the order-17 maps."""
from itertools import combinations, permutations
from pathlib import Path
from SmallOrbits import field

# q, direct and circular row labels, R and character sums on extra rows.
expected = [
    (3, 1, 1, [], []), (5, 1, 1, [], []), (7, 1, 1, [], []),
    (9, 3, 2, [4], [-4]), (11, 2, 3, [4], [18]),
    (13, 2, 3, [5, 5], [-30, -30]),
    (17, 1, 2, [6]*7, [8, -136, -136, 8, -8, 8, -8]),
    (19, 1, 4, [5, 6], [110, 62]), (23, 1, 2, [6, 6], [84, 84])]


def check(q, direct, circle, radii, sums):
    p, degree, xi, log, sub = field(q)
    n = q*q-1
    d = (q+1)//2
    power = list(log)
    assert all(log[y] == i for i, y in enumerate(power))

    def exp(i):
        return power[i % n]

    def affine(x, a, b):
        return 0 if x == a else exp(log[sub(x, a)]-log[sub(b, a)])

    def canonical(S):
        return min(tuple(sorted((log[affine(x, a, b)] * p**j) % n for x in S if x != a))
                   for a, b in permutations(S, 2) for j in range(degree))

    def subline(S):
        # Move each possible marked pole to infinity, then count marks
        # on affine lines. For two anchors the quotient must be in F_q.
        best = 0
        for pole in [None, *S]:
            row = S if pole is None else {0} | {exp(-log[sub(x, pole)]) for x in S if x != pole}
            for a, b in combinations(row, 2):
                count = 2 + sum(log[affine(x, a, b)] % (q+1) == 0 for x in row if x != a)
                best = max(best, count)
        return best

    rows = Path(__file__).with_name("SmallOrbits.txt").read_text("ascii").splitlines()[1:]
    sets, counts = [], []
    for row in rows:
        field_q, code, m, _, number, data = row.split()
        if int(field_q) != q:
            continue
        assert int(code) == xi
        S = {0} | {exp(2*int(i)) for i in data.split(",")}
        assert len(S) == int(m)
        sets.append(S)
        counts.append(int(number))
    alpha = exp(d)
    base = {0} | {exp(i*(q+1)) for i in range(q-1)}
    D = {x for x in base if log[sub(x, alpha)] % 2 == 0} | {alpha}
    A = {exp(d+2*i*(q-1)) for i in range(d)}
    if q % 4 == 3:
        D.add(sub(0, alpha))
        A.add(0)
    assert canonical(D) == canonical(sets[direct-1])
    assert canonical(A) == canonical(sets[circle-1])
    if q >= 9:
        assert counts[direct-1] * 2 * (1+(q % 4 == 3)) == q*q*n
        assert counts[circle-1] == q*q*(q-1)
        assert subline(D) == subline(A) == d
    extra = [S for i, S in enumerate(sets, 1) if i not in (direct, circle)]
    assert [subline(S) for S in extra] == radii
    assert [sum((-1)**(sum(log[sub(z, x)] for x in S) % 2)
                for z in [0, *power] if z not in S) for S in extra] == sums
    if q == 17:
        S, U = sets[3:5]
        assert {0} | {exp(26-log[x]) for x in S if x} == U
        assert {affine(x, exp(2), 1) for x in S} == {exp(q*log[x]) if x else 0 for x in S}
        assert {affine(x, exp(78), exp(24)) for x in S} == S
    return len(sets)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert sum(check(*args) for args in expected) == 30
    print("All small rows, branch sums and transformations verified.")
