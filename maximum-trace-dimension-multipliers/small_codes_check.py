import itertools, sys, random
# GF(q^m) for (q,m) in (2,2),(2,3),(3,2) with q prime
def field(q,m,poly):
    # elements as tuples (coeffs low->high) encoded int base q
    N=q**m
    def toc(a): return [(a//q**i)%q for i in range(m)]
    def frc(c): return sum((c[i]%q)*q**i for i in range(m))
    mul=[[0]*N for _ in range(N)]
    for a in range(N):
        for b in range(N):
            ca,cb=toc(a),toc(b); r=[0]*(2*m)
            for i in range(m):
                for j in range(m): r[i+j]+=ca[i]*cb[j]
            for d in range(2*m-1,m-1,-1):
                c=r[d]%q
                if c:
                    for i in range(m+1): r[d-m+i]-=c*poly[i]
            mul[a][b]=frc(r[:m])
    add=[[frc([x+y for x,y in zip(toc(a),toc(b))]) for b in range(N)] for a in range(N)]
    def pw(a,e):
        r=1
        for _ in range(e): r=mul[r][a]
        return r
    tr=[]
    for a in range(N):
        s=0; x=a
        for i in range(m): s=add[s][x]; x=pw(x,q)
        tr.append(s)  # in prime field: s is element with only const coeff
    return N,mul,add,tr
q,m,n,k=map(int,sys.argv[1:5]); poly={(2,2):[1,1,1],(2,3):[1,1,0,1],(3,2):[2,2,1]}[(q,m)]
N,mul,add,tr=field(q,m,poly)
def span(G):
    S={tuple([0]*n)}
    for g in G:
        S={tuple(add[x][mul[c][y]] for x,y in zip(s,g)) for s in S for c in range(N)}
    return S
seen=set(); cnt=0; bad=0
vecs=list(itertools.product(range(N),repeat=n))
random.seed(1)
gens = itertools.combinations(vecs[1:],k) if N**(n*k)<3e6 else (tuple(random.choice(vecs[1:]) for _ in range(k)) for _ in range(200000))
for G in gens:
    C=frozenset(span(G))
    if len(C)!=N**k or C in seen: continue
    seen.add(C)
    # d_i condition: subcodes of dim i support >= i*m
    nz=[c for c in C if any(c)]
    ok=True
    def supp(D): return sum(1 for j in range(n) if any(d[j] for d in D))
    if k>=1 and min(supp([c]) for c in nz) < m: ok=False
    if ok and k>=2:
        for a,b in itertools.combinations(nz,2):
            D=span([a,b])
            if len(D)==N*N and supp(D)<2*m: ok=False;break
    if ok and k>=3:
        for a,b,c in itertools.combinations(nz,3):
            D=span([a,b,c])
            if len(D)==N**3 and supp(D)<3*m: ok=False;break
    if not ok: continue
    cnt+=1
    good=False
    for a in itertools.product(range(1,N),repeat=n):
        if all(any(tr[mul[a[j]][c[j]]] for j in range(n)) for c in nz): good=True;break
    if not good:
        bad+=1; print('COUNTEREXAMPLE',sorted(G),flush=True)
        if bad>3: break
print(q,m,n,k,'codes satisfying',cnt,'bad',bad)
