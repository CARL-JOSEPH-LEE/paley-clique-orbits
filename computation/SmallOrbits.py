"""Classify all inclusion-maximal cliques at the endpoint below order 25^2.

Python 3.10+. A row represents zero together with the powers g^(2i)
given by the last field. Field elements are encoded in base p, low digit
first. Take g equal to X modulo X^(2e) - xi(X), where q=p^e.
"""
from itertools import permutations


def field(q):
    p = 3 if q == 9 else q
    assert p >= 3 and all(p % i for i in range(2, p))
    deg = 4 if q == 9 else 2
    n = p**deg - 1
    assert n == q*q - 1
    place = [p**j for j in range(deg)]

    def diff(u, v):
        return sum(t*((u//t - v//t) % p) for t in place)

    for xi in range(1, n+1):
        if xi % p == 0:
            continue
        log = {}
        z = 1
        while z and z not in log:
            log[z] = len(log)
            c, rem = divmod(z*p, n+1)
            z = sum(t*((rem//t + c*(xi//t)) % p) for t in place)
        if z == 1 and len(log) == n:
            return p, deg, xi, log, diff
    raise ValueError(q)


def classify(q):
    p, deg, xi, log, diff = field(q)
    n, m = q*q-1, (q+q%4)//2
    assert log[p-1] == n//2 and n%4 == 0
    base = tuple(a for a in log if a != 1 and log[a]%2 == log[diff(a, 1)]%2 == 0)
    assert len(base) == (q*q-5)//4
    nbr = [sum(1 << j for j, b in enumerate(base) if a != b and log[diff(a, b)]%2 == 0)
           for a in base]
    whole = (1 << len(base))-1

    def search(depth, candidates, extensions):
        if depth == 0:
            if extensions == 0:
                yield ()
            return
        while candidates.bit_count() >= depth:
            first = candidates & -candidates
            candidates ^= first
            i = first.bit_length()-1
            for later in search(depth-1, candidates & nbr[i], extensions & nbr[i]):
                yield (base[i],) + later

    def code(xs):
        return tuple(sorted(log[x]//2 for x in xs if x))

    def images(xs):
        for a, b in permutations(xs, 2):
            de = log[diff(b, a)]
            re = [(log[diff(t, a)]-de) % n for t in xs if t != a]
            assert all(i % 2 == 0 for i in re)
            for j in range(deg):
                yield tuple(sorted(i*p**j % n // 2 for i in re))

    found = {code((0, 1) + tail): (0, 1) + tail for tail in search(m-2, whole, whole)}
    while found:
        x = min(found)
        block = set(images(found[x]))
        assert x == min(block) and block <= found.keys()
        for y in block:
            del found[y]
        count, rem = divmod(len(block)*q*q*n, 2*m*(m-1))
        assert rem == 0
        yield q, xi, m, len(block), count, ','.join(map(str, x))


if __name__ == "__main__":
    print("q xi size normalized count square-indices")
    for q in [3, 5, 7, 9, 11, 13, 17, 19, 23]:
        for row in classify(q):
            print(*row)
