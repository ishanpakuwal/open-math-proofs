from lst import *
from math import comb, factorial
def paperAmp(s1,q1,s2,q2):
    if s1%2 and s2%2:
        n=(s1+s2+1)//2; m=(s1+1)//2
        if (q1,q2)==(1,-1): return (-1)**((m-1)*(n-1))*comb(n,m-1)
        if (q1,q2)==(-1,1): return (-1)**(m*(n-1))*comb(n,m)
        if (q1,q2)==(-1,-1): return (-1)**(m*n)*comb(n+1,m)
        return 0
    if s1%2==0 and s2%2==0:
        n=(s1+s2)//2; m=s1//2; return (-1)**(n*(m+1))*comb(n,m)
    if s1%2==0:
        if q2!=-1: return 0
        n=(s1+s2+1)//2; m=s1//2; return (-1)**(n*(m+1))*comb(n,m)
    if q1!=-1: return 0
    n=(s1+s2+1)//2; m=(s1+1)//2; return (-1)**(m*(n-1))*comb(n,m)
def w(sz,q,st):
    d=(sz-q)//2; return factorial(d)*(-1)**(d*(d-1)//2+st*d)
def W(L,s): 
    v=1
    for r,(h,q) in enumerate(s): v*=w(size(L,s,r),q,h+1)
    return v
from fractions import Fraction
for L in range(3,11):
    bad=0;badg=0
    allst=[s for h in range(1,L) for s in states(L,h)]
    for s in allst:
        if len(s)<3: continue
        for amp in (amp1,paperAmp):
            r2={}
            for c,t in qterms(L,s,amp):
                for c2,t2 in qterms(L,t,amp): r2[t2]=r2.get(t2,0)+c*c2
            if any(r2.values()): bad+=1
    if L%2==0:
        for s in allst:
            if len(s)<2: continue
            A=dict((t,c) for c,t in qterms(L,s,paperAmp)); B=dict((t,c) for c,t in qterms(L,s,amp1))
            for t in set(A)|set(B):
                if Fraction(A.get(t,0))!=Fraction(B.get(t,0)*W(L,t),W(L,s)): badg+=1
    print(L,'nilpotency failures',bad,'gauge failures',badg)
