from math import gcd,prod
from collections import Counter
from Check import primes
def pairs():
    for y in range(3,1300):
        rhs = (2**271)*(y**38)
        for x in range(2,y):
            d=gcd(x,y);u=x//d
            if u**y>rhs*x**38: continue
            G=gcd(x**(y//d),y**u)**d
            n=x**y+y**x
            if n <= rhs*x**38*G and (x,y) not in [(2,4),(2,6)]: yield x,y,n,G
if __name__=='__main__':
    data=list(pairs())
    for k in [5,7,9,11,13,15]:
        K=prod(p for p in primes if p<2**k)
        v=Counter(); nc=0; nb=0; ncR=0; nbR=0
        for x,y,n,g in data:
            q=gcd(n,K)
            if n%(q*q): v['single']+=1; continue
            if q==1:
                L=n.bit_length()//k
                v['rough']+=1; ncR+=L; nbR+=n.bit_length()
            else:
                L=0
                while n%q==0: L+=1;n//=q
                v['powerful']+=1
            nc+=L; nb+=n.bit_length()
        print(k,K.bit_length(),v,nc,nb,ncR,nbR,flush=True)
