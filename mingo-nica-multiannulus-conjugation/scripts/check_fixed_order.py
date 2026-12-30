import itertools,sys
def cycles(p):
    n=len(p); seen=[0]*n; c=0
    for i in range(n):
        if not seen[i]:
            c+=1; j=i
            while not seen[j]: seen[j]=1; j=p[j]
    return c
def comp(a,b): return tuple(a[b[i]] for i in range(len(b)))  # a∘b
def inv(a):
    r=[0]*len(a)
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
def joint(t,g):
    n=len(t); par=list(range(n))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for i in range(n):
        for j in (t[i],g[i]): par[f(i)]=f(j)
    return len({f(i) for i in range(n)})
def run(ps):
    n=sum(ps); l=len(ps)
    gs=[]; s=0
    for p in ps:
        g=list(range(n))
        for k in range(p): g[s+k]=s+(k+1)%p
        gs.append(tuple(g)); s+=p
    gam=list(range(n))
    for g in gs:
        for i in range(n):
            if g[i]!=i: gam[i]=g[i]
    gam=tuple(gam); go=tuple((i+1)%n for i in range(n))
    planar=set(); disc=set()
    for t in itertools.permutations(range(n)):
        a=cycles(t)
        if a+cycles(comp(inv(t),gam))==n-l+2*joint(t,gam): planar.add(t)
        if a+cycles(comp(inv(t),go))==n+1: disc.add(t)
    # closure under conjugation by gamma_i
    S=set(disc); frontier=list(disc)
    while frontier:
        t=frontier.pop(); 
        for g in gs:
            for h in (g,inv(g)):
                u=comp(comp(h,t),inv(h))
                if u not in S: S.add(u); frontier.append(u)
    print(ps,'planar',len(planar),'closure',len(S),'closure⊆planar',S<=planar,'equal',S==planar)
    return planar,S
if __name__=="__main__":
  for ps in [(2,2),(3,2),(2,1,1),(1,1,1),(2,2,1),(2,2,2),(3,2,1),(3,3,1),(2,2,2,1)]:
    if sum(ps)<=8: run(ps)
