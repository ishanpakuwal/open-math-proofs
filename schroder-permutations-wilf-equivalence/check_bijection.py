"""Checks for the proof of Reifegerste's Conjecture 5.2.
For permutations of length n <= N (0-based values):
 (1) the board map Phi (rearrange the points of the board C into the unique
     placement with no 21 inside C) is a bijection Av(12..k) -> Av(213..k);
 (2) pi avoids T_m  <=>  Phi(pi) avoids T_m;
 (3) Lemma: in Av(12..k) and in Av(213..k), if some inversion has its corner in C
     with SW count s >= 1, some inversion has its corner outside C with SW count >= s.
Usage: python3 check_bijection.py m k N
"""
import itertools, sys, bisect
def contains(p,pat):
    k=len(pat)
    for idx in itertools.combinations(range(len(p)),k):
        v=[p[i] for i in idx]
        if all((v[a]<v[b])==(pat[a]<pat[b]) for a in range(k) for b in range(a+1,k)): return True
    return False
def avoidsT(p,m):  # T_m = patterns s_1..s_{m-2} m (m-1)
    n=len(p)
    for b in range(n):
        for a in range(b):
            if p[a]>p[b] and sum(1 for i in range(a) if p[i]<p[b])>=m-2: return False
    return True
def chainNE(p,x,y,L):  # increasing subsequence of length L strictly NE of cell (x,y)?
    best=[]
    for j in range(x+1,len(p)):
        if p[j]>y:
            t=bisect.bisect_left(best,p[j])
            if t==len(best): best.append(p[j])
            else: best[t]=p[j]
    return len(best)>=L
def Phi(p,k):
    inC=lambda x,y: chainNE(p,x,y,k-2)
    X=[x for x in range(len(p)) if inC(x,p[x])]; Y=sorted(p[x] for x in X)
    sols=[]
    for perm in itertools.permutations(Y):
        if not all(inC(x,y) for x,y in zip(X,perm)): continue
        pts=list(zip(X,perm))
        if any(y1>y2 and inC(x2,y1) for (x1,y1),(x2,y2) in itertools.combinations(pts,2)): continue
        sols.append(perm)
    assert len(sols)==1
    q=list(p)
    for x,y in zip(X,sols[0]): q[x]=y
    return tuple(q)
m,k,N=map(int,sys.argv[1:4])
inc=tuple(range(k)); p213=(1,0)+tuple(range(2,k))
for n in range(1,N+1):
    perms=list(itertools.permutations(range(n)))
    A=[p for p in perms if not contains(p,inc)]
    img={p:Phi(p,k) for p in A}
    bij=len(set(img.values()))==len(A) and all(not contains(q,p213) for q in img.values()) \
        and len(A)==sum(1 for p in perms if not contains(p,p213))
    pres=all(avoidsT(p,m)==avoidsT(img[p],m) for p in A)
    lemma_ok=True
    for p in perms:
        for pat in (inc,p213):
            if contains(p,pat): continue
            inC=lambda x,y: chainNE(p,x,y,k-2)
            cnt=lambda x,y: sum(1 for i in range(x) if p[i]<y)
            inv=[(a,b) for a in range(n) for b in range(a+1,n) if p[a]>p[b]]
            inside=max([cnt(a,p[b]) for a,b in inv if inC(a,p[b])],default=0)
            outside=max([cnt(a,p[b]) for a,b in inv if not inC(a,p[b])],default=0)
            if inside>=1 and outside<inside: lemma_ok=False
    print(f"m={m} k={k} n={n}: Phi bijection {bij}; preserves T_m-avoidance {pres}; lemma {lemma_ok}; "
          f"|Av(T_m,12..k)|={sum(1 for p in A if avoidsT(p,m))}")
