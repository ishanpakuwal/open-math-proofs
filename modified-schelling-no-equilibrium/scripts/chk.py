import itertools
from fractions import Fraction as F
E=[(0,4),(0,5),(0,6),(1,4),(2,5),(3,6),(4,5),(4,6),(5,6)]; n=7
N={v:set() for v in range(n)}
for a,b in E: N[a].add(b); N[b].add(a)
def u(s,v,t): occ=[w for w in N[v] if s[w]]; return F(sum(1 for w in occ if s[w]==t),len(occ)+1)
cnt=0
for s in set(itertools.permutations([1,1,1,2,2,2,0])):
    cnt+=1; ne=True
    for v in range(n):
        if not s[v]: continue
        t=s[v]; cur=u(s,v,t); s2=list(s); s2[v]=0
        for w in range(n):
            if s2[w]==0 and w!=v and u(s2,w,t)>cur: ne=False;break
        if not ne: break
    if ne: print("NE",s)
print(cnt)
