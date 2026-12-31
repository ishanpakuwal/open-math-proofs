import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from nul import *
def N0(n,k): return n-rank(S(n,k)) if n>0 else 0
def Nn(n,k): return n-rank(A(n,k)) if n>0 else 0
for k in [3,5,7,9]:
    K=k*k+k
    v=[N0(n,k) for n in range(0,2*K+2)]
    w=[Nn(n,k) for n in range(0,2*K+2)]
    ok=True
    for n in range(2*K+1):
        d=v[n+1]-v[n]
        if abs(d)>1 or (d==0 and v[n]!=0): ok=False; print("step",k,n,v[n],v[n+1])
    for n in range(1,2*K+1):
        if v[n]>0 and v[n-1]>v[n]<v[n+1]: ok=False; print("valley",k,n)
    print(k,ok, ''.join(str(x) if x<10 else '*' for x in v[:2*K+1]))
    print(k,'N ', ''.join(str(x) if x<10 else '*' for x in w[:2*K+1]))
