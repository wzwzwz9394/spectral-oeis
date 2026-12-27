"""Independent exact checks of the finite ranges of Appendix C.
Ignore every congruence filter and test all prime bases in the stated boxes.
"""
from math import isqrt
def primes(bound):
    keep = bytearray([1])*bound
    for p in range(2,isqrt(bound-1)+1):
        if keep[p]:
            keep[p*p:bound:p] = b'\0'*len(range(p*p,bound,p))
    for x in range(2,bound):
        if keep[x]:
            yield x

def bracket(P,n,b):
    u = (P**n-1)//(P-1)
    lo,hi=0,1<<((u.bit_length()+b-1)//b)
    while hi-lo>1:
        t=(hi+lo)//2
        if t**b<=u:lo=t
        else:hi=t
    assert lo**b < u < (lo+1)**b,(P,n,b,lo)

assert 2**83>=41**15 and 68921**5>=41**15 and 2858**7>=41**15 and 159**11>=41**15
assert 2**(8*59-33)>=41**75 and 159**55>=41**75 and (12**23)**8>41**75*159**33
assert 181585**23>=41**75 and 6026**64>=41**150 and 29**16>2*6026**6
checks=[
    (512,[5],[3]),
    (181585,[7],[5]),
    (6026,[7],[11,13]),
    (68921,[11],[3]),
    (2858,[13],[3]),
    (159,[n for n in primes(89) if n>=17],[3]),
    (159,[n for n in primes(59) if n>=11],range(5,23,2)),
]
total=0
for bound,lengths,exponents in checks:
    count=0
    for p in primes(bound):
        for n in lengths:
            for b in exponents:
                bracket(p,n,b)
                count+=1
    total+=count
    print('p <',bound, 'n', lengths, 'b',list(exponents),'strict intervals',count)
print('Total strict intervals',total)
for M,num,den,W in [(3,2,5,94280),(5,11,25,97979),(11,23,50,99585),(12,11,24,99652)]:
    assert M*M*W*W <= (M*M-1)*10**10
    assert 3*M*num <= 2*(M-1)*den
    assert 23*num*10**15 <= 8*den*((96467+73299)*196850*W-2*10**15)
print('All four rational slopes verified')
