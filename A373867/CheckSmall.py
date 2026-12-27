"""Recheck the arithmetic of PowerTest.lean and Rows.lean on a direct scan of (x,y)."""
from Candidates import pairs,prod,gcd,primes
from collections import Counter
P=[p for p in primes if p<512]
K=prod(P)
def count(n,q,fuel=13):
    if not fuel or n % q: return 0
    e=2*count(n,q*q,fuel-1)
    return e+(n%q**(e+1)==0)
def root(n,k,stats):
    h=(n.bit_length()-1)//k+1
    a=(1<<h)
    if h <= 25:
        a=0
        for j in reversed(range(h)):
            stats['binary']+=1
            m=a+(1<<j)
            if m**k<n:a=m
        return a
    for j in range(k+16):
        stats['newton']+=1
        b=((k-1)*a+n//a**(k-1))//k
        if a<=b: return a
        a=b
    return a
def check():
    stats=Counter()
    largest_y=0
    for x,y,n,g in pairs():
        largest_y=max(largest_y,y)
        stats['pairs'] += 1
        q=gcd(n,K)
        if q==1:
            L=(n.bit_length()-1)//9
            e=0
        else:
            e=count(n,q)
            assert 0<e and n%(q**e)==0 and n%(q**(e+1))
            L=e
        for k in range(2,L+1):
            if e%k: continue
            stats['tested']+=1
            r=root(n,k,stats)
            assert r**k<n<(r+1)**k,(x,y,k,r)
    print(stats)
    print("Largest y",largest_y)
    assert largest_y < 1152
    assert stats['pairs'] == 11987
    for x,y,a,k in [(2,4,2,5),(2,6,10,2)]:
        assert x**y+y**x == a**k
        assert x**y+y**x <= 2**271*(x*y)**38*gcd(x**y,y**x)
    print("Including both exceptions", stats['pairs']+2)
if __name__=='__main__':check()
