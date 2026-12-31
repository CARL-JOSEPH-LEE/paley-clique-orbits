"""Exact certificate for Appendix B.7. Run with ordinary Python 3.10+."""
from collections import Counter
from functools import lru_cache
from math import isqrt


def size(p):
    return (p+3)//2 + (p % 4 == 3)


def equations(p, X, Y):
    """Dimension guaranteed in degrees at most (X-1,Y-1) on all the marks."""
    n = size(p)
    D = (p+3)//2
    assert 2*X-1 <= p-D and D+X-1 < p
    g = 3*p+5
    c = min(D, (g+Y)//Y)
    J = X*n+2*D-c
    assert p <= J and (J+p-1)//p+Y-1 <= min(n, p-2)
    upper = (g+Y)*J + g*p*(Y-1) + Y*c*(c+1)//2

    def phi(h):
        u = max(0, (h-1)//Y)
        return (D+1+u)*h - Y*u*(u+1)//2

    lo, hi = 0, min(n, X*Y)+1
    while hi-lo > 1:
        h = (lo+hi)//2
        if (n-h)*phi(h)+h*phi(h-1) <= upper:
            lo = h
        else:
            hi = h
    return X*Y-lo


@lru_cache(None)
def delta(a, b, r):
    assert min(a, b) >= 1 and r >= 0
    g = (a-1)*(b-1)
    v = g+r
    if r < g:
        for i in range(b):
            j = r//(i+1)
            if j < a:
                v = min(v, a*i+b*j-(i+1)*(j+1)+1+r)
    return v


def U(e, l, nu):
    k, h = (l-1)//(2*e), (l-1-nu)//(2*e)
    return k*l-e*k*(k+1)+(h+1)*(l-nu)-e*h*(h+1)


def component(p, e):
    assert 2 <= e < p
    t = 2*isqrt(e*(e-1)*(p+1))
    for m in range(max(2*e, t-5), t+2*e+25):
        l = m//2+1-e
        if (m-2*l)*U(e, l, 0)+2*l*U(e, l, 1) > l*(e-1)*(p+1):
            return m-1
    raise ArithmeticError((p, e))


def correlations(p):
    chi = [-1]*p
    chi[0] = 0
    for i in range(1, (p+1)//2):
        chi[i*i % p] = 1
    sq = [i*i % p for i in range(p)]
    sign = (-1)**((p+1)//2)
    corr = []
    for a in range(2, p):
        t, v = -4*a % p, (a+1) % p
        val = -sign*chi[a]*sum(chi[(s+t) % p]*chi[v-i] for i, s in enumerate(sq))
        assert (p+1-val) % 4 == 0 and val*val <= 4*p
        corr.append(val)
    return sorted(corr, reverse=True)


def line(p):
    M = p+1
    c = isqrt(4*p)
    c -= (c-M) % 4
    special = p in (877, 881, 907, 911, 919)
    if special:
        vals = correlations(p)
        counts = Counter(vals)
        sums = Counter()
        for u, a in counts.items():
            for v, b in counts.items():
                sums[(u+v)//2] += 2*a*b
        scores = []
        for s in sorted(sums, reverse=True):
            scores.extend([s]*min(sums[s], M-len(scores)))
    for R in range((M+c)//4, 2, -1):
        h = size(p)-R
        J = h if p % 4 == 1 else (h+1)//2
        assert J >= 3
        row = M+(J-1)*c
        if special:
            row = M+vals[0]+sum(scores[:J-2])
        if M*J*R <= (M-R)*row:
            return R
    return 2


@lru_cache(None)
def common(p, j):
    if j == 0:
        return 0
    if j == 1:
        return line(p)
    return max(j*j, component(p, j), *(common(p, i)+common(p, j-i) for i in range(1, j)))


def outside(n, m, j, systems):
    """All rectangle sizes below include the constant term unless called degrees."""
    data = [(X-j, Y-j, k) for X, Y, k in systems]
    if any(X*Y < k for X, Y, k in data):
        return -1

    @lru_cache(None)
    def single(u, v):
        assert min(u, v) > 0
        if u < v:
            u, v = v, u
        w = n
        for X, Y, k in data:
            t = k-max(0, X-u)*max(0, Y-v)
            if t > 0:
                w = min(w, u*(Y-1)+v*(X-1)-delta(u, v, t-1))
        return w

    @lru_cache(None)
    def product(a, b):
        if min(a, b) == 0:
            return a+b
        w = min(single(a, b), a*(m-2*j) if a == b else a*a+b*b)
        for u in range(a//2+1):
            for v in range(b+1):
                if u+v:
                    w = max(w, product(u, v)+product(a-u, b-v))
        return w

    best = n
    for X, Y, k in data:
        if k == 1:
            best = min(best, product(X-1, Y-1))
            continue
        high = -1
        for a in range(X):
            for b in range(Y):
                if X == Y and a != b:
                    continue
                x, y = X-1-a, Y-1-b
                if (x+1)*(y+1) < k:
                    break
                if min(x, y) == 0 or (x+1)*(y+1) == k:
                    off = 0
                else:
                    off = min(2*x*y-delta(x, y, k-2), single(x, y))
                high = max(high, product(a, b)+off)
        best = min(best, high)
    return best


def group(primes):
    cutoffs = (38, 42, 48, 54, 55)
    n = max(map(size, primes))
    systems = []
    for Y in range(5, (max(cutoffs)+2)//2+1):
        for X in range(Y, max(cutoffs)+3-Y):
            k = min(equations(p, X, Y) for p in primes)
            if k > 0:
                systems.append((X, Y, k))
    prev = None
    for m in cutoffs:
        rows = [v for v in systems if v[0]+v[1] <= m+2]
        b = min(Y-1 for X, Y, k in rows)
        if prev is not None:
            b = min(b, max(prev))
        val = {}
        for j in range(b+1):
            need = min(size(p)-common(p, j) for p in primes)
            prior = n if prev is None else max(
                v+(i-j)*(m-2*j) for i, v in prev.items() if i >= j)
            if prior < need:
                continue
            w = min(prior, outside(n, m, j, rows))
            if w >= max(0, need):
                val[j] = w
        print(primes[0], primes[-1], m, len(rows), val)
        if not val:
            return
        prev = val
    raise ArithmeticError((primes, val))


def certificate():
    primes = [p for p in range(877, 1301) if all(p % i for i in range(2, isqrt(p)+1))]
    for lo, hi in ((877, 907), (907, 947), (947, 1301)):
        group([p for p in primes if lo <= p < hi])


if __name__ == "__main__":
    certificate()
