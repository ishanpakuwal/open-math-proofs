import itertools
from check_fixed_order import cycles, comp, inv, joint
def run(ps):
    n=sum(ps); l=len(ps)
    blocks=[]; s=0
    for p in ps: blocks.append(list(range(s,s+p))); s+=p
    gs=[]
    for B in blocks:
        g=list(range(n))
        for k,x in enumerate(B): g[x]=B[(k+1)%len(B)]
        gs.append(tuple(g))
    gam=list(range(n))
    for B in blocks:
        for k,x in enumerate(B): gam[x]=B[(k+1)%len(B)]
    gam=tuple(gam)
    gos=set()
    for perm in itertools.permutations(range(1,l)):
        for start in range(l if False else 1):
            order=[0]+list(perm)
            seq=[x for b in order for x in blocks[b]]
            go=[0]*n
            for k,x in enumerate(seq): go[x]=seq[(k+1)%n]
            gos.add(tuple(go))
    planar=set(); disc=set()
    for t in itertools.permutations(range(n)):
        a=cycles(t)
        if a+cycles(comp(inv(t),gam))==n-l+2*joint(t,gam): planar.add(t)
        for go in gos:
            if a+cycles(comp(inv(t),go))==n+1: disc.add(t); break
    S=set(disc); fr=list(disc)
    while fr:
        t=fr.pop()
        for g in gs:
            for h in (g,inv(g)):
                u=comp(comp(h,t),inv(h))
                if u not in S: S.add(u); fr.append(u)
    print(ps,len(planar),len(S),S<=planar,S==planar)
    return planar,S
if __name__=='__main__':
    for ps in [(1,1,1),(2,1,1),(2,2,1),(2,2,2),(3,2,1),(1,1,1,1),(2,1,1,1),(2,2,1,1)]:
        P,S=run(ps)
        if ps==(2,2,2) or ps==(1,1,1,1):
            miss=sorted(P-S)[:5]; print(' missing e.g.',miss)
