import itertools, sys
from functools import lru_cache
n=int(sys.argv[1])
pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
def RG(E):
    # des-generating poly over acyclic orientations: edge (i,j) i<j oriented j->i is descent
    m=len(E); coeffs=[0]*(m+1)
    adj=E
    for mask in range(1<<m):
        # orientation: bit=1 means j->i (descent)
        succ=[[] for _ in range(n)]
        for k,(i,j) in enumerate(E):
            if mask>>k&1: succ[j].append(i)
            else: succ[i].append(j)
        # acyclic check
        indeg=[0]*n
        for u in range(n):
            for v in succ[u]: indeg[v]+=1
        st=[u for u in range(n) if indeg[u]==0]; cnt=0
        while st:
            u=st.pop(); cnt+=1
            for v in succ[u]:
                indeg[v]-=1
                if indeg[v]==0: st.append(v)
        if cnt==n: coeffs[bin(mask).count('1')]+=1
    while coeffs and coeffs[-1]==0: coeffs.pop()
    return coeffs
def divide(p,a):  # divide by [a]_q = 1+...+q^(a-1)
    p=p[:]; d=[1]*a; out=[0]*(len(p)-a+1)
    if len(p)<a: return None
    for k in range(len(out)-1,-1,-1):
        c=p[k+a-1]; out[k]=c
        for t in range(a): p[k+t]-=c
    return out if all(x==0 for x in p) else None
def qfactor(p):
    if p==[1]: return True
    for a in range(len(p),1,-1):
        r=divide(p,a)
        if r is not None and qfactor(r): return True
    return False
def nicepeo(E):
    nb=[set() for _ in range(n)]
    for i,j in E: nb[i].add(j); nb[j].add(i)
    @lru_cache(None)
    def ok(S):  # S frozenset remaining vertices; can we eliminate last vertex repeatedly
        if len(S)<=1: return True
        for v in S:
            N=nb[v]&S
            if all(b in nb[a] for a in N for b in N if a<b) and (all(u<v for u in N) or all(u>v for u in N)):
                if ok(S-{v}): return True
        return False
    return ok(frozenset(range(n)))
cex=[]; tot=0
for mask in range(1<<len(pairs)):
    E=[pairs[k] for k in range(len(pairs)) if mask>>k&1]
    tot+=1
    f=qfactor(RG(E)); g=nicepeo(E)
    if f!=g: cex.append((E,f,g))
print("n",n,"graphs",tot,"mismatches",len(cex))
for c in cex[:10]: print(c)
