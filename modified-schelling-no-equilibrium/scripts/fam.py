import itertools,sys
from fractions import Fraction as F
def test(m,counts):
    n=2*m+1; N={v:set() for v in range(n)}
    K=[0]+list(range(1,m+1))
    for a,b in itertools.combinations(K,2): N[a].add(b);N[b].add(a)
    for i in range(1,m+1): N[i].add(m+i); N[m+i].add(i)
    def u(s,v,t): occ=[w for w in N[v] if s[w]]; return F(sum(1 for w in occ if s[w]==t),len(occ)+1)
    agents=[0]*(n-sum(counts))
    for t,c in enumerate(counts): agents+=[t+1]*c
    for s in set(itertools.permutations(agents)):
        ok=True
        for v in range(n):
            if not s[v]: continue
            t=s[v]; cur=u(s,v,t); s2=list(s); s2[v]=0
            if any(s2[w]==0 and w!=v and u(s2,w,t)>cur for w in range(n)): ok=False;break
        if ok: return s
    return None
for m in range(2,6):
    for k in range(2,5):
        for counts in itertools.combinations_with_replacement(range(1,2*m+1),k):
            if sum(counts)!=2*m: continue
            r=test(m,counts)
            if r is None: print("NO NE m=%d counts=%s"%(m,counts),flush=True)
