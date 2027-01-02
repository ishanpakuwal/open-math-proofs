import sys, math
from collections import Counter, deque
from sympy.utilities.iterables import partitions
def zs(n, alt=False):
    out=set()
    for p in partitions(n):
        z=1
        for k,m in p.items(): z*=k**m*math.factorial(m)
        if alt:
            # even perms only; class in S_n splits in A_n iff all parts distinct odd
            sign=sum((k-1)*m for k,m in p.items())%2
            if sign: continue
            split=all(m==1 and k%2==1 for k,m in p.items())
            zA = z//2 if split else z   # |C_{A_n}| = z/2 unless split (then z)
            zA = z if split else z//2
            size=(math.factorial(n)//2)//zA
        else:
            size=math.factorial(n)//z
        if size>1: out.add(size)
    return sorted(out)
def diam(vals):
    V=vals; n=len(V)
    adj=[[j for j in range(n) if j!=i and (V[i]%V[j]==0 or V[j]%V[i]==0)] for i in range(n)]
    best=0; comps=0; seen=[False]*n
    for s in range(n):
        if not seen[s]:
            comps+=1
        dist=[-1]*n; dist[s]=0; q=deque([s])
        while q:
            x=q.popleft()
            for y in adj[x]:
                if dist[y]<0: dist[y]=dist[x]+1; q.append(y)
        for i in range(n):
            if dist[i]>=0: seen[i]=True
        best=max(best,max(dist))
    return best,comps
for n in range(int(sys.argv[2]) if len(sys.argv)>2 else 3,int(sys.argv[1])+1):
    a=diam(zs(n)); b=diam(zs(n,True)) if n>=4 else None
    print(n,"S",a,"A",b,flush=True)
