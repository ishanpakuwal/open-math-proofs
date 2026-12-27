# Independent check of two counterexamples to Oh-Postnikov-Yoo (2008) Conjecture 24.
# R_G(q) = sum over acyclic orientations of q^{#edges oriented from larger to smaller label}.
import itertools
def RG(n,E):
    c={}
    for o in itertools.product((0,1),repeat=len(E)):
        arcs=[(j,i) if b else (i,j) for (i,j),b in zip(E,o)]   # (tail, head); i<j
        # acyclic iff some ordering of vertices makes all arcs go forward
        ok=any(all(pos[t]<pos[h] for t,h in arcs) for pos in [dict(zip(p,range(n))) for p in itertools.permutations(range(1,n+1))])
        if ok:
            d=sum(1 for t,h in arcs if t>h); c[d]=c.get(d,0)+1
    return [c.get(k,0) for k in range(max(c)+1)]
def qprod(a_list):
    p=[1]
    for a in a_list:
        r=[0]*(len(p)+a-1)
        for i,x in enumerate(p):
            for t in range(a): r[i+t]+=x
        p=r
    return p
def has_nice_peo(n,E):
    nb={v:set() for v in range(1,n+1)}
    for i,j in E: nb[i].add(j); nb[j].add(i)
    for order in itertools.permutations(range(1,n+1)):
        good=True
        for k,v in enumerate(order):
            P=nb[v]&set(order[:k])
            if not all(b in nb[a] for a in P for b in P if a!=b): good=False;break
            if not (all(u<v for u in P) or all(u>v for u in P)): good=False;break
        if good: return True
    return False
ex={
 "non-chordal (contains the induced 4-cycle 1-3-4-5)": (6,[(1,3),(1,5),(1,6),(2,3),(2,4),(2,6),(3,4),(4,5)],[3,3,2,2,2,2]),
 "chordal": (6,[(1,2),(1,3),(1,4),(1,6),(2,3),(3,4),(3,6),(4,5),(4,6),(5,6)],[4,3,3,3,2]),
}
for name,(n,E,fac) in ex.items():
    R=RG(n,E); Q=qprod(fac)
    print(name); print("  edges:",E)
    print("  R_G(q) coefficients:",R)
    print("  product of q-numbers",fac,":",Q, " equal:",R==Q)
    print("  has a nice perfect elimination ordering:",has_nice_peo(n,E))
