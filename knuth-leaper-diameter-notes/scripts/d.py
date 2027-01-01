import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from collections import deque
def diam(r,s,m,n):
    V=[(x,y) for x in range(m) for y in range(n)]
    idx={v:i for i,v in enumerate(V)}
    adj=[[] for _ in V]
    for (x,y),i in idx.items():
        for dx,dy in [(r,s),(s,r),(r,-s),(s,-r),(-r,s),(-s,r),(-r,-s),(-s,-r)]:
            if (x+dx,y+dy) in idx: adj[i].append(idx[(x+dx,y+dy)])
    best=0
    for src in range(len(V)):
        d=[-1]*len(V); d[src]=0; q=deque([src])
        while q:
            u=q.popleft()
            for w in adj[u]:
                if d[w]<0: d[w]=d[u]+1; q.append(w)
        best=max(best,max(d))
    return best
if __name__=="__main__":
  r=int(sys.argv[1])
  for s in range(r+1,int(sys.argv[2])):
    if gcd(r+s,s-r)!=1: continue
    print(r,s,diam(r,s,r+s,2*s),flush=True)
