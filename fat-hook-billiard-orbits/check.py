"""Checks for the fat-hook billiard write-up.
sigma_nullity: Hemmer's formula sigma(lambda) = nullity over F2 of the mod-2 Laplacian of the cell graph.
sigma_T: number of cycles of T(k) = h(k + b mod H), H = m+n, h rotates [0,m) by L = a-b.
"""
import sys
from math import gcd

def sigma_nullity(rows):
    cells=[(i,j) for i,r in enumerate(rows) for j in range(r)]
    idx={c:k for k,c in enumerate(cells)}
    piv={}; r=0
    for (i,j) in cells:
        v=0; d=0
        for di,dj in ((1,0),(-1,0),(0,1),(0,-1)):
            c=(i+di,j+dj)
            if c in idx: v|=1<<idx[c]; d+=1
        if d%2: v|=1<<idx[(i,j)]
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; r+=1; break
    return len(cells)-r

def sigma_T(a,b,m,n):
    H=m+n; L=a-b
    T=[]
    for k in range(H):
        j=(k+b)%H
        T.append((j+L)%m if j<m else j)
    seen=[False]*H; c=0
    for k in range(H):
        if not seen[k]:
            c+=1
            while not seen[k]: seen[k]=True; k=T[k]
    return c

def sigma_T_doubled(a,b,m,n):
    # the 2H-state cut model before halving (half the number of cycles)
    H=m+n; L=a-b; N=2*H
    def right(p):
        q=(p+m)%N
        return ((q+2*L)%(2*m)-m)%N if q<2*m else p
    T=[right((p+2*b)%N) for p in range(N)]
    seen=[False]*N; c=0
    for p in range(N):
        if not seen[p]:
            c+=1
            while not seen[p]: seen[p]=True; p=T[p]
    assert c%2==0
    return c//2

assert [sigma_nullity(l) for l in ([4,3,1],[5,2,1],[4,3,3],[5,4,4,4])]==[1,2,3,4]  # Hemmer Fig. 1.1
MAXMN=int(sys.argv[1]) if len(sys.argv)>1 else 8
MAXA=int(sys.argv[2]) if len(sys.argv)>2 else 30
tot=0; fam={'L%m==0':0,'b%H==0':0,'n%b==0':0,'m%a==0':0}
for m in range(1,MAXMN+1):
  for n in range(1,MAXMN+1):
    H=m+n
    for a in range(2,MAXA+1):
      for b in range(1,a):
        L=a-b
        s=sigma_nullity([a]*m+[b]*n)
        assert s==sigma_T(a,b,m,n)==sigma_T_doubled(a,b,m,n),(a,b,m,n)
        # periodicity
        assert s==sigma_T(a+H,b+H,m,n)==sigma_T(a+m,b,m,n)
        if L%m==0: assert s==gcd(b,H); fam['L%m==0']+=1
        if b%H==0: assert s==gcd(L,m)+n; fam['b%H==0']+=1
        if n%b==0: assert s==gcd(a,m); fam['n%b==0']+=1
        if m%a==0: assert s==gcd(n,b)+L; fam['m%a==0']+=1
        tot+=1
print('all checks passed: %d fat hooks (m,n<=%d, a<=%d); family cases %s'%(tot,MAXMN,MAXA,fam))
