"""Independent finite certificate for Appendix B.7. Run python -B CrossArithmetic.py.

The two groups cover 877..919 and 929..1297. Section B.5 permits any list
of rectangles with transposes. We verify only 13 widths and use one
outside witness for each degree under consideration.
"""
from functools import cache
from math import isqrt

# X, Y, lower dimension in each group. Zero omits the rectangle.
WIDTHS = (
    (18, 17,   2,   0), (24, 15,  45,  43), (25, 15,  54,  52),
    (30, 10,  11,   9), (29, 15,  91,  89), (35,  9,  11,   7),
    (33, 16, 149, 146), (35, 15, 147, 144), (36, 14, 132, 129),
    (42,  8,   5,   1), (40, 14, 166, 162), (43, 13, 160, 156),
    (43, 14, 191,   0),
)
# Required numbers outside a divisor of type (j,j), j = 0,...,9.
NEED = ((440, 385, 330, 275, 220, 164, 108, 35, 0, 0),
        (466, 405, 350, 295, 235, 175, 111, 35, 0, 0))


def dimensions(p, n, rows):
    D, g = (p+3)//2, 3*p+5
    for X, Y, k in rows:
        c = min(D, g//Y+1)
        J = X*n+2*D-c
        assert 2*X-1 <= p-D and D+X-1 < p
        assert J >= p and (J-1)//p+Y <= min(n, p-2)
        # A single forbidden rank in (2). Sum the successive bands of phi.
        h = X*Y+1-k
        assert 1 <= h <= X*Y
        if h <= n:
            def phi(v):
                return (D+1)*v + sum(range(v-Y, 0, -Y))
            upper = (g+Y)*J+g*p*(Y-1)+Y*c*(c+1)//2
            assert (n-h)*phi(h)+h*phi(h-1) > upper, (p, X, Y)


@cache
def top_count(p, c):
    """Count only the parameters attaining c in (9)."""
    chi = [0]+[1 if pow(i, (p-1)//2, p) == 1 else -1 for i in range(1,p)]
    count = 0
    for a in range(2,p):
        b = pow(a, -1, p)
        if b < a:
            continue
        t = sum(chi[((1+a-s)*(s*s-4*a)) % p] for s in range(p))
        score = (-1)**((p-1)//2)*chi[a]*t
        assert score*score <= 4*p and (p+1-score) % 4 == 0
        # The substitution s -> s/a gives C_(1/a) = chi(a) C_a.
        count += int(score == c) + int(a != b and chi[a]*score == c)
    return count


def inside(p, n, need):
    assert n >= need[0]
    # Charge e times min_j (n-need[j])/j to each block of degree e <= 6.
    # Such charges sum to at most n-need[j] at total degree j <= 7.
    # A single block of degree seven can use the whole budget for j = 7.
    def budget(e):
        return min((n-need[j])*e//j for j in range(1,8)) if e < 7 else n-need[7]

    M = p+1
    c = isqrt(4*p)
    c -= (c-M) % 4
    for r in range(budget(1)+1, (M+c)//4+1):
        L = n-r if p%4 == 1 else (n-r+1)//2
        assert L >= 3
        excess = (M-r)*(M+(L-1)*c)-M*r*L
        if excess >= 0:
            # At most 2 q^2 of the L-2 pairs can average c. Every other
            # pair loses at least two by the congruence in (7).
            q = top_count(p,c)
            assert excess < (M-r)*2*max(0, L-2-2*q*q), (p,r)
    for e in range(1,8):
        assert budget(e) >= max(2, e*e)  # fibers and unequal pairs
        if e == 1:
            continue
        m = budget(e)+1
        assert 2*e <= m <= n and e < p
        l = m//2+1-e
        tail = sum(range(l-2*e, 0, -2*e))
        u0, u1 = l+2*tail, tail+sum(range(l-1, 0, -2*e))
        assert (m-2*l)*u0+2*l*u1 > (e-1)*M*l, (p,e)


@cache
def delta(a, b, r):
    # Enumerate both indices of (13). Boundary indices give zero saving.
    assert min(a,b) > 0 and r >= 0
    saving = max(((b-i)*(a-j) for i in range(1,b) for j in range(1,a)
                  if i*j > r), default=0)
    return (a-1)*(b-1)+r-saving


def outside(rows, m, j, ceiling, witness):
    degrees = [(X-1-j, Y-1-j, k) for X,Y,k in rows]
    if any((x+1)*(y+1) < k for x,y,k in degrees):
        return -1

    @cache
    def curve(u, v):
        # Test (15) on both orientations, also for a generic member in (16).
        bound = ceiling
        for x,y,k in degrees:
            for a,b in ((u,v),(v,u)):
                t = k-max(0,x+1-a)*max(0,y+1-b)
                if t > 0:
                    bound = min(bound, a*y+b*x-delta(a,b,t-1))
        return bound

    @cache
    def fixed(a, b):
        # Peel one integral nonfiber factor. Fibers alone cost at most a+b.
        best = a+b
        for u in range(1,a+1):
            for v in range(1,b+1):
                cap = u*(m-2*j) if u == v else u*u+v*v
                best = max(best, min(cap,curve(u,v))+fixed(a-u,b-v))
        return best

    # Choose the largest Y at the specified X. A and B are degrees here.
    A, B, k = max(r for r in degrees if r[0] == witness-1-j)
    if B == 0:
        return A+1-k  # univariate interpolation on distinct coordinates
    assert k >= 2
    best = -1
    for x in range(A+1):
        for y in range(B+1):
            if (x+1)*(y+1) < k:
                continue
            off = 0
            if x*y and (x+1)*(y+1) > k:
                off = min(curve(x,y), 2*x*y-delta(x,y,k-2))
            best = max(best, fixed(A-x,B-y)+off)
    return best


def verify():
    if not __debug__:
        raise RuntimeError("Run without -O so certificate assertions are active.")
    primes = [p for p in range(877,1301) if all(p%i for i in range(2,isqrt(p)+1))]
    assert len(primes) == 61
    for g,need in enumerate(NEED):
        group = [p for p in primes if (p >= 929) == g]
        assert len(group) == (7, 54)[g]
        rows = [(x,y,k[g]) for x,y,*k in WIDTHS if k[g]]
        sizes = [(p+3)//2+(p%4 == 3) for p in group]
        for p,n in zip(group,sizes):
            dimensions(p,n,rows)
            inside(p,n,need)
        states = None
        # Witness lists are indexed by j. Every zero must already be excluded by
        # the preceding cutoff, including all ways the divisor can shrink.
        for m, witnesses in (
                (38, [24]*6+[25,25,30,30]),
                (42, [0]*5+[29,29,29,35]),
                (48, [0]*4+[33,33 if g else 36,36,42]),
                (54, [0]*5+[40,43,0]),
                (55, [0]*5+[43,0,0])):
            current = [row for row in rows if sum(row[:2]) <= m+2]
            assert states is None or 2*max(states) <= m  # quotient estimate in §7
            survivors = {}
            for j in range(min(y for x,y,k in current)):
                # Allow every descent i -> j, even if j was absent last time.
                prior = max(sizes) if states is None else max(
                    (w+(i-j)*(m-2*j) for i,w in states.items() if i >= j), default=-1)
                if prior < need[j]:
                    continue
                assert witnesses[j] and 2*j <= m
                w = min(prior, outside(current, m, j, max(sizes), witnesses[j]))
                if g == 0 and m == 55 and j == 5:
                    assert w == 163 < need[j] == 164
                if w >= need[j]:
                    survivors[j] = w
            if g == 0 and m == 54:
                assert survivors == {5: 164}
            print(group[0], group[-1], m, survivors)
            states = survivors
            if not states:
                break
        assert not states
    print("Verified all 61 primes from 877 through 1297.")


if __name__ == "__main__":
    verify()
