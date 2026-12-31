import sys
# grow n from the low end; prune if low digits of n^2 already violate monotonicity
def run(b,Lmax):
    good={d for d in range(1,b-1) if d*d%(b-1)==0}
    best={}  # bad digit -> max run, with example
    nodes=0
    # state: (n, k, lastdigit) where n < b^k, lastdigit = digit k-1 of n
    stack=[(d,1,d) for d in range(1,b)]
    sols=0
    while stack:
        n,k,ld=stack.pop(); nodes+=1
        sq=n*n
        # check low k digits of sq monotone (nonincreasing upward)
        x=sq; prev=None; ok=True
        for i in range(k):
            dd=x%b; x//=b
            if prev is not None and dd>prev: ok=False;break
            prev=dd
        if not ok: continue
        # n itself a solution?
        x=sq; prev=None; ok2=True
        while x:
            dd=x%b; x//=b
            if prev is not None and dd>prev: ok2=False;break
            prev=dd
        if ok2:
            sols+=1
            ds=[]; y=n
            while y: ds.append(y%b); y//=b
            i=0
            while i<len(ds):
                j=i
                while j<len(ds) and ds[j]==ds[i]: j+=1
                u=ds[i]
                if u not in good and j-i>best.get(u,(0,))[0]: best[u]=(j-i,ds[::-1])
                i=j
        if k<Lmax:
            for d in range(1,ld+1):
                stack.append((n+d*b**k,k+1,d))
    return nodes,sols,best
b=int(sys.argv[1]);L=int(sys.argv[2])
nodes,sols,best=run(b,L)
print("b",b,"L",L,"nodes",nodes,"sols",sols)
for u in sorted(best): print(" bad digit",u,"max run",best[u][0],"ex",''.join(f'{c:x}' if c<16 else f'[{c}]' for c in best[u][1]))
