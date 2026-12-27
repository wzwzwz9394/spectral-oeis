def add(*args):return [sum(a[i] for a in args if i < len(a)) for i in range(max(map(len,args)))]
def times(x,c):return [a*c for a in x]
def mul(a,b):return add(*[times([0]*j+a,bj) for j,bj in enumerate(b)])
def power(a,n):return [1] if n==0 else mul(a,power(a,n-1))
def rep(a,n):return add(*[power(a,j) for j in range(n)])
def shift(a,x):return add(*[times(power([x,1],i),ai) for i,ai in enumerate(a)])
def scaled(a):return add(*[times(power(a,j),6**(6-j)) for j in range(7)])
def P31():
 P=[63,70,80,96,128,256]
 P1=add(P,[1])
 T=[128**2]+[4*128**2]*10
 return add(T,times(power(P,2),-1)), add(power(P1,2),times(T,-1))
def P713():
 y=[0,1,6]
 q=[6**6]*13
 return add(q,times(scaled(add(y,[-1])),-1)),add(scaled(y),times(q,-1))
def lean_p(a):
 return ' + '.join((str(c)+'*z^'+str(i) if i else str(c)) for i,c in enumerate(a) if c)
if __name__=='__main__':
 for p,m in [(P31(),60),(P713(),2)]:
  for i,v in enumerate(p):
   print(v)
   print(shift(v,m))
   print(lean_p(shift(v,m)))
