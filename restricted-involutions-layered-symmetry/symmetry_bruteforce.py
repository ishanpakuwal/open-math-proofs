# Brute-force check of Egge's Conjecture 6.10: |I_n(3412,[l1..lm])| is symmetric in (l1..lm).
import itertools
def contains(p,pat):
    k=len(pat)
    for idx in itertools.combinations(range(len(p)),k):
        v=[p[i] for i in idx]
        if all((v[a]<v[b])==(pat[a]<pat[b]) for a in range(k) for b in range(a+1,k)): return True
    return False
def involutions(n):
    def rec(rem,p):
        if not rem: yield tuple(p); return
        i=rem[0]
        p[i]=i; yield from rec(rem[1:],p)
        for j in rem[1:]:
            p[i]=j;p[j]=i; yield from rec([r for r in rem[1:] if r!=j],p)
    yield from rec(list(range(n)),[None]*n)
def layered(ls):
    p=[];base=0
    for l in ls: p+= list(range(base+l,base,-1)); base+=l
    return tuple(x-1 for x in p)
NMAX=10
I={n:[p for p in involutions(n) if not contains(p,(2,3,0,1))] for n in range(NMAX+1)}
def compositions(s):
    if s==0: yield (); return
    for f in range(1,s+1):
        for r in compositions(s-f): yield (f,)+r
bad=0; tested=0
for s in range(2,8):
    seen=set()
    for c in compositions(s):
        key=tuple(sorted(c))
        if key in seen or len(c)<2: continue
        seen.add(key)
        vals={}
        for perm in set(itertools.permutations(c)):
            vals[perm]=tuple(sum(1 for p in I[n] if not contains(p,layered(perm))) for n in range(NMAX+1))
        tested+=1
        if len(set(vals.values()))>1: bad+=1; print("ASYMMETRIC",vals)
print("multisets tested:",tested,"asymmetric:",bad,"(all n <=",NMAX,")")
