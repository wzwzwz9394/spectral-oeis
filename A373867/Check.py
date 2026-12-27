"""Independent exact numerical check of a reduction of OEIS A373867.
Run with python3 -B Check.py. No mathematical library assumed.
"""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
import sys

LIMIT, K = 6144, 398
# 2^p <= x^y+y^x < 2 * 8192^6144
MAX_EXP = LIMIT * 13
sieve = bytearray([1]) * (MAX_EXP + 1)
for p in range(2, isqrt(MAX_EXP) + 1):
    if sieve[p]:
        for j in range(p * p, MAX_EXP+1, p):
            sieve[j] = 0
primes = [i for i in range(2, MAX_EXP+1) if sieve[i]]
small = [p for p in primes if p < 128]

@lru_cache(None)
def moduli(p):
    # If N=B^p and q=dp+1 is prime, either q | N or N^d = 1 mod q.
    out, d = [], 0
    while len(out) < (9 if p < 11 else 3):
        d += 2
        q = d*p + 1
        if all(q % a for a in range(3, isqrt(q)+1, 2)):
            out.append((q, d))
    return out

def root(n, p):
    if p == 2:
        b = isqrt(n)
        return b if b*b == n else None
    for q, d in moduli(p):
        if pow(n, d, q) not in (0, 1):
            return None
    lo, hi = 1, 1 << ((n.bit_length()+p-1)//p)
    while hi - lo > 1:
        mid = (lo+hi)//2
        if mid**p <= n:
            lo = mid
        else:
            hi = mid
    return lo if lo**p == n else None

def pp(n):
    # All exponents divide each positive valuation.
    # Without a prime divisor below 128, every possible base is >= 128.
    assert 1 < n and n.bit_length() <= MAX_EXP + 1
    g = (n & -n).bit_length()-1
    n0 = n >> g
    for q in small[1:]:
        if g == 1:
            return None
        if n0 % q == 0:
            v = 0
            while n0 % q == 0:
                n0 //= q
                v += 1
            g = gcd(g, v)
    cap = g if g else (n.bit_length()-1)//7
    for p in primes:
        if p > cap:
            break
        if g % p:
            continue
        b = root(n, p)
        if b is not None:
            return b, p
    return None

def max_u(y):
    # C > u^y. If u^(y-K)>y^K, then C>(u*y)^K.
    if y <= K:
        return y-1
    lo, hi, rhs = 1, y, y**K
    while lo+1 < hi:
        m = (lo+hi)//2
        if m**(y-K) <= rhs:
            lo = m
        else:
            hi = m
    return lo

def verify():
    stats, hits = Counter(), []
    for n in (2, 3, 17, 131, 157, 2017):
        for p in (2, 3, 5, 7, 11, 79, 701):
            h = pp(n**p)
            assert h and h[0]**h[1] == n**p
    assert not pp(17)
    for y in range(3, LIMIT):
        umax = max_u(y)
        for x in range(2, y):
            stats['pairs'] += 1
            # Replay the entire box in Pham (2026) independently.
            paper = (y <= 550 if x <= 11 else y <= 400)
            if paper:
                stats['paper'] += 1
            else:
                d = gcd(x, y)
                u = x // d
                if u > umax:
                    stats['bound_u'] += 1
                    continue
            a, b = x**y, y**x
            if not paper:
                # gcd(x^y,y^x)=gcd(x^v,y^u)^d
                v = y // d
                g = gcd(x**v, y**u)**d
                if a+b > g*(u*y)**K:
                    stats['bound_C'] += 1
                    continue
            n = a + b
            ans = pp(n)
            if ans:
                assert ans[0]**ans[1] == n and ans[1] >= 2
                hits.append((x, y, *ans))
            stats['exact_power_tests'] += 1
        if y % 1024 == 0:
            print('through', y, dict(stats), flush=True)
    print('python', sys.version.split()[0], 'K', K, 'LIMIT', LIMIT)
    print('complete', dict(stats))
    print('hits (x, y, base, prime exponent)', hits)
    assert hits == [(2, 4, 2, 5), (2, 6, 10, 2)]
    assert stats['paper'] == 80901
    assert stats['pairs'] == (LIMIT-2)*(LIMIT-3)//2
    assert stats['pairs'] == stats['exact_power_tests'] + stats['bound_C'] + stats['bound_u']

if __name__ == '__main__':
    verify()
