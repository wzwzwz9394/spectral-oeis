"""Exact arithmetic checks for Appendix B. Run with python3 -B Independent.py."""
from math import isqrt
from fractions import Fraction as F
from Polys import P31,P713,shift

def prime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def R(x,m): return (x**m-1)//(x-1)
def verify(x,m,n):
 q=R(x,m)
 left,right=2,3
 while R(right,n)<=q: left,right=right,2*right
 while left+1<right:
  mid=(left+right)//2
  if R(mid,n)<=q:left=mid
  else:right=mid
 assert R(left,n)<q<R(left+1,n),(x,m,n,q)
def run():
 assert (2+F(23,8)*F(40026,100000))**2*F(143,128)>(2+F(23,8)*F(11,24))**2
 print('Slope comparison at 12 verified')
 for (f,g),t in [(P31(),60),(P713(),2)]:
  for h in f,g:
   c=shift(h,t)
   assert min(c)>=0 and c[0]>0
   print('Nonnegative coefficients, lowest power first:',c)
 for u,v,w in [(2,119,1),(3,59,2),(32,29,2),(592,23,2)]:
  assert u**(5*v-80)*w**192>=41**96
 print('Four cutoffs verified')
 cases11=[(x,11,3) for x in range(2,60)]
 cases2=[(2,m,n) for m in range(23,119) if prime(m) for n in range(17,m) if prime(n)]
 cases23=[(x,23,n) for x in range(3,592,2) for n in [17,19]]
 cases29=[(x,m,n) for x in range(3,32,2) for m in range(29,59) if prime(m)
          for n in range(17,m) if prime(n)]
 for cases in cases11,cases2,cases23,cases29:
  for x,m,n in cases: verify(x,m,n)
  print('Checked',len(cases),'strict intervals')
 print('All checks passed')
if __name__=='__main__': run()
