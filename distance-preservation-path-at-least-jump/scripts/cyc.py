import itertools,sys
def stable_exists(n,d,k=3):
    dem={(i,(i+1)%k):d for i in range(k)}
    def cost(a,p): return sum(max(0,dd-abs(p[a]-p[b])) for (x,b),dd in dem.items() if x==a)
    for p in itertools.permutations(range(n),k):
        p=list(p); ok=True; occ=set(p)
        for a in range(k):
            c=cost(a,p); o=p[a]
            for v in range(n):
                if v in occ: continue
                p[a]=v
                if cost(a,p)<c: ok=False
                p[a]=o
            if not ok: break
        if ok: return p
    return None
for n in range(4,13):
    print(n,[ (d, stable_exists(n,d) is None) for d in range(2,n)])
