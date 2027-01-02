import itertools, random, sys
q=int(sys.argv[1]); Q=q*q
ns={3:2,5:2,7:3,9:None}[q]   # t^2 = ns (nonsquare mod q); for q=3 use t^2=-1=2
# elements a+b t encoded a+q*b
def add(x,y): return ((x%q+y%q)%q)+q*((x//q+y//q)%q)
def mul(x,y):
    a,b=x%q,x//q; c,d=y%q,y//q
    return ((a*c+b*d*ns)%q)+q*((a*d+b*c)%q)
def neg(x): return ((-(x%q))%q)+q*((-(x//q))%q)
inv={}
for x in range(1,Q):
    for y in range(1,Q):
        if mul(x,y)==1: inv[x]=y
def frob(x): return (x%q)+q*((-(x//q))%q)
sq=set(mul(x,x) for x in range(1,Q))
INF=Q
def app(M,s,x):
    a,b,c,d=M
    if x==INF:
        y=INF
    else:
        y=frob(x) if s else x
    if y==INF:
        return INF if c==0 else mul(a,inv[c])
    num=add(mul(a,y),b); den=add(mul(c,y),d)
    if den==0: return INF
    return mul(num,inv[den])
# enumerate PGL(2,Q) representatives: normalize
mats=[]
for a,b,c,d in itertools.product(range(Q),repeat=4):
    det=add(mul(a,d),neg(mul(b,c)))
    if det==0: continue
    # normalize: first nonzero of (a,b,c,d)... choose representative with first nonzero entry =1
    first=next(v for v in (a,b,c,d) if v)
    if first!=1: continue
    mats.append(((a,b,c,d), det in sq))
print('PGL size',len(mats),file=sys.stderr)
perms=[]
for (M,issq) in mats:
    for s in (0,1):
        p=tuple(app(M,s,x) for x in range(Q+1))
        perms.append((p,issq,s))
# coset label: (issq, s): PSL=(T,0), delta=(F,0), phi=(T,1), deltaphi=(F,1)
def image(S):
    S=frozenset(S); img=set()
    for p,issq,s in perms:
        if frozenset(p[x] for x in S)==S: img.add((issq,s))
    return img
target={(True,0),(False,1)}
# twisted elements
tw=[pp for pp in perms if (not pp[1]) and pp[2]==1]
found=0
random.seed(1)
for k in range(4,Q):
    hits=0
    for trial in range(int(sys.argv[2])):
        g=random.choice(tw)[0]
        # orbits of <g>
        seen=set(); orbs=[]
        for x in range(Q+1):
            if x in seen: continue
            o=[x]; y=g[x]
            while y!=x: o.append(y); y=g[y]
            seen|=set(o); orbs.append(o)
        # random union of orbits of total size k
        random.shuffle(orbs); S=[]
        for o in orbs:
            if len(S)+len(o)<=k: S+=o
        if len(S)!=k: continue
        im=image(S)
        if im==target:
            print('q',q,'k',k,'S',sorted(S),'image',im); hits+=1; break
    if hits==0: print('q',q,'k',k,'none found')
