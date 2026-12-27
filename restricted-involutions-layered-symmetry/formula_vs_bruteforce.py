import itertools, sys
N=int(sys.argv[1])
# ---- power series helpers (lists of length N+1) ----
def mul(a,b):
    c=[0]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j in range(N+1-i):
                if b[j]: c[i+j]+=x*b[j]
    return c
def add(a,b): return [x+y for x,y in zip(a,b)]
def sub(a,b): return [x-y for x,y in zip(a,b)]
def inv(a):  # a[0]=1
    r=[0]*(N+1); r[0]=1
    for n in range(1,N+1): r[n]=-sum(a[k]*r[n-k] for k in range(1,n+1))
    return r
X=[0,1]+[0]*(N-1); ONE=[1]+[0]*N; ZERO=[0]*(N+1)
def motzkin_bounded(top, noflat_top):
    # GF of Motzkin excursions with height <= top, and no flat step at height top if noflat_top
    if top<0: return ZERO
    G=ONE
    for h in range(top,-1,-1):
        flat = ZERO if (h==top and noflat_top) else X
        inner = mul(mul(X,X),G) if h<top else ZERO
        G=inv(sub(sub(ONE,flat),inner))
    return G
def E(l):  # excursions all of whose components have cap < l
    if l<=0: return ZERO
    if l%2==0: return motzkin_bounded(l//2-1, False)
    r=(l-1)//2
    return motzkin_bounded(r, True)
H=N+1
def Qmat(l):
    El=E(l); e=mul(X,El)
    c = add(X,mul(mul(X,X),ONE)) if l==1 else mul(mul(X,X),sub(El,E(l-2)))
    ce=mul(c,El)
    ep=[ONE]
    for _ in range(2*H): ep.append(mul(ep[-1],e))
    Q=[[ZERO]*H for _ in range(H)]
    for h in range(H):
        for hp in range(H):
            s=ZERO
            for g in range(min(h,hp)+1): s=add(s,ep[h-g+hp-g])
            Q[h][hp]=mul(ce,s)
    return Q
# W_h: all paths from h to 0 staying >=0, length <= N
W=[ZERO]*H
cnt=[[0]*(N+1) for _ in range(H+N+2)]
# DP over length: number of paths from h to 0 of length n
dp={}
for n in range(N+1):
    for h in range(H+N+1):
        if n==0: dp[(h,n)]=1 if h==0 else 0
        else:
            v=dp.get((h,n-1),0)+dp.get((h+1,n-1),0)+(dp.get((h-1,n-1),0) if h>0 else 0)
            dp[(h,n)]=v
for h in range(H): W[h]=[dp[(h,n)] for n in range(N+1)]
def apply(Q,V): return [ (lambda h: sum_ser([mul(Q[h][k],V[k]) for k in range(H)]))(h) for h in range(H)]
def sum_ser(L):
    s=ZERO
    for t in L: s=add(s,t)
    return s
def formula(ls):
    V=W
    for l in reversed(ls): V=apply(Qmat(l),V)
    return sub(W[0],V[0])
# ---- brute force ----
def layered(ls):
    p=[];base=0
    for l in ls: p+= list(range(base+l,base,-1)); base+=l
    return tuple(x-1 for x in p)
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
inv3412={n:[p for p in involutions(n) if not contains(p,(2,3,0,1))] for n in range(0,10)}
for ls in [(1,),(2,),(3,),(1,2),(2,1),(1,3),(3,1),(2,2),(1,2,3),(3,1,2),(2,3,1),(1,1,2),(2,1,1),(1,2,1),(2,2,1),(1,3,2),(3,3,1),(1,1,1,2)]:
    f=formula(list(ls))
    bf=[sum(1 for p in inv3412[n] if not contains(p,layered(ls))) for n in range(10)]
    print(ls, "formula",f[:10],"brute",bf, "OK" if f[:10]==bf else "MISMATCH")
