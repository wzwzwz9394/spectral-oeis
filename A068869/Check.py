"""Separate check by trial division and the Legendre criterion up to 100000."""
from math import isqrt, factorial
from collections import Counter
bound=100000
moduli=[p for p in range(100003,102000,4) if all(p%q for q in range(2,isqrt(p)+1))][:48]
residues=[1]*len(moduli)
seen=Counter()
for n in range(1,bound):
    residues=[n*x%p for p,x in zip(moduli,residues)]
    for p,x in zip(moduli,residues):
        z=(x+n*n)%p
        if pow(z,(p-1)//2,p)==p-1:
            t=pow(z,(p-3)//4,p)
            assert (z*t*t+1)%p==0
            seen[p]+=1
            break
    else:
        raise RuntimeError(n)
assert sum(seen.values())==bound-1
print('direct trial primes', dict(seen))
print('excluded all indices from 1 through',bound-1, 'inclusive')
print('first 16 deltas:',[(isqrt(factorial(i)-1)+1)**2-factorial(i) for i in range(1,17)])
