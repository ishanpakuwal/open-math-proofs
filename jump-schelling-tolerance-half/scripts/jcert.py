import itertools
from fractions import Fraction as F
E=[(0,6),(0,7),(0,8),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(3,6),(4,7),(5,8)]
n=9; N=[set() for _ in range(n)]
for a,b in E: N[a].add(b); N[b].add(a)
def fr(pl,v,col):
    s=sum(1 for w in N[v] if pl[w]==col); d=sum(1 for w in N[v] if pl[w] is not None)
    return F(0) if d==0 else F(s,d)
bad=0; cnt=0
for e in range(n):
    rest=[v for v in range(n) if v!=e]
    for R in itertools.combinations(rest,4):
        pl=[None]*n
        for v in rest: pl[v]= 'R' if v in R else 'B'
        ok=False
        for u in rest:
            fo=fr(pl,u,pl[u])
            if fo>F(1,2): continue
            pl2=pl[:]; pl2[e]=pl[u]; pl2[u]=None
            if fr(pl2,e,pl[u])>fo: ok=True;break
        cnt+=1
        if not ok: bad+=1; print('nocert',pl)
print(cnt,bad)
