"""Check the arithmetic metadata and interval coverage in the adjacent GramRuns.txt.

Run with Python 3.8+ and optionally --through P to detect a missing final prime.
The run log alone cannot verify exit statuses, checksums or Gram inequalities.
"""
import argparse
from math import isqrt
from pathlib import Path


HEADER = "p xi rmax orbits first end matrices retries rounds checksum"


def prime(p):
    return p >= 2 and all(p % t for t in range(2, isqrt(p) + 1))


def factors(n):
    t = 2
    while t * t <= n:
        if n % t == 0:
            yield t
            while n % t == 0:
                n //= t
        t += 1
    if n > 1:
        yield n


def field_code(p):
    # In the basis 1,X with X^2 = a + bX, use binary powers to prove order
    # p^2-1. The skipped b=0 cases have order at most 2(p-1).
    order = p * p - 1
    powers = [order // t for t in factors(order)]

    def x_power(a, b, exponent):
        u, v = 1, 0
        for bit in bin(exponent)[2:]:
            u, v = (u*u + a*v*v) % p, (2*u + b*v)*v % p
            if bit == "1":
                u, v = a*v % p, (u + b*v) % p
        return u, v

    for code in range(p + 1, p*p):
        b, a = divmod(code, p)
        if pow(b*b + 4*a, (p - 1)//2, p) != p - 1:
            continue  # The quadratic must be irreducible.
        if all(x_power(a, b, e) != (1, 0) for e in powers):
            return code
    raise ValueError(f"no primitive field code at p={p}")


def orbit_count(p):
    # Burnside on S3 times Frobenius. Two 3-cycles fix the primitive sixth
    # roots if nonreal. Each of three transpositions times Frobenius is
    # conjugate to x -> 1/x^p. Its eligible fixed points satisfy x^d=(-1)^d
    # for d=(p+1)/2, excluding -1 and also 1 when d is even.
    identity = (p - 1)*(p - 3)//4
    cycles = 4 if p % 3 == 2 else 0
    twisted = (p - 1)//2 - (p % 4 == 3)
    return (identity + cycles + 3*twisted)//12


def rmax(p):
    M, c = p + 1, isqrt(4*p)
    marks = (p + p % 4)//2 + 1
    size = 1 if p % 4 == 1 else 2
    best = 2
    for r in range(3, (M + c)//4 + 1):
        j = (marks - r + size - 1)//size
        bound = M + (j - 1)*c
        if r <= M*bound // (M*j + bound):
            best = r
    return best


def check(lines, through):
    if len(lines) < 2 or lines[0].split() != HEADER.split():
        raise ValueError("expected the GramRuns header and at least one row")
    intervals, expected = {}, {}
    for row, line in enumerate(lines[1:], 2):
        fields = line.split()
        if len(fields) != 10 or not all(v.isdecimal() for v in fields):
            raise ValueError(f"line {row} requires ten unsigned integers")
        p, xi, cap, count, start, end, m, retries, rounds, digest = map(int, fields)
        if not (251 <= p <= 877 and prime(p)):
            raise ValueError(f"line {row} has an invalid archive prime {p}")
        if p not in expected:
            expected[p] = field_code(p), rmax(p), orbit_count(p)
        if (xi, cap, count) != expected[p]:
            raise ValueError(f"line {row} expected (xi, rmax, orbits) = {expected[p]}")
        if not (start < end <= count and m <= end - start and retries <= 3*m):
            raise ValueError(f"line {row} has an invalid interval or trial count")
        # A success on pass i>0 takes 7 + 11(i-1) failed rounds and 1..11
        # more. At most min(m,retries) charts can reach a positive pass.
        minimum = m + 11*retries - 4*min(m, retries)
        if not (minimum <= rounds <= 7*m + 11*retries and digest < 2**64):
            raise ValueError(f"line {row} has an impossible round count or checksum range")
        intervals.setdefault(p, []).append((start, end))

    last = max(intervals)
    for p in range(251, max(last, through) + 1):
        if not prime(p):
            continue
        cursor = 0
        for start, end in sorted(intervals.get(p, [])):
            if cursor != start:
                raise ValueError(f"p={p} expected rank {cursor}, found {start}")
            cursor = end
        if cursor != orbit_count(p):
            raise ValueError(f"p={p} missing coverage from rank {cursor}")
    total = sum(count for _, _, count in expected.values())
    print(f"Metadata and coverage OK for {len(intervals)} primes from 251 through {last}"
          f" ({total} ranks, {len(lines)-1} rows). Gram witnesses require a separate replay.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=251, help="minimum last prime")
    args = parser.parse_args()
    if not (251 <= args.through <= 877 and prime(args.through)):
        parser.error("--through must be a prime from 251 to 877")
    try:
        check(Path(__file__).with_name("GramRuns.txt").read_text("ascii").splitlines(), args.through)
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from None
