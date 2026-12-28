# Hyperplane T of an LLD space over F_2 with mrk T = 2n-1, F = GF(2^n)
import itertools
POLY={1:0b11,2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011}
def mul(a,b,k):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a>>k: a^=POLY[k]
    return r
def rank(rows):
    rows=list(rows); r=0; piv=[]
    basis=[]
    for v in rows:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
for n in range(2,7):
    k=n; e=1  # quotient by <1>: psi(z) = z with bit 0 dropped... need kernel exactly <e>=<1>: psi(z)= z>>1? kernel of z->z>>1 is {0,1}. linear yes.
    psi=lambda z: z>>1
    N=1<<k
    def Lp(a,x,y): return (mul(a,x,k), psi(mul(a,y,k)^mul(mul(a,a,k),x,k)))
    def g(x,y): return (y,0)
    enc=lambda p: p[0]|(p[1]<<k)
    pts=[(x,y) for x in range(N) for y in range(N)]
    # rank of each nonzero T element = dim U - dim ker
    ok_rank=True
    for a in range(1,N):
        ker=[p for p in pts if Lp(a,*p)==(0,0)]
        if len(ker)!=2: ok_rank=False
    # g not in T: g kills (1,0); T elements don't (a!=0)
    gnot = all(Lp(a,1,0)!=(0,0) for a in range(1,N))
    # LLD of S = T + <g>: every nonzero x killed by some nonzero element
    lld=True
    for p in pts:
        if p==(0,0): continue
        found=any(Lp(a,*p)==(0,0) for a in range(1,N)) or any(tuple(u^v for u,v in zip(g(*p),Lp(a,*p)))==(0,0) for a in range(N))
        if not found: lld=False
    # linearity in a (additivity)
    add=all(tuple(u^v for u,v in zip(Lp(a,*p),Lp(b,*p)))==Lp(a^b,*p) for a in range(N) for b in range(N) for p in pts[:50])
    print('n',n,'dimU',2*n,'dimV',2*n-1,'all nonzero T rank 2n-1',ok_rank,'g notin T',gnot,'S LLD',lld,'additive',add)
