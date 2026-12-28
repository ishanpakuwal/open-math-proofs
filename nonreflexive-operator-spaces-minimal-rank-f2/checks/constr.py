import itertools, sys
import numpy as np
POLY={1:0b11,2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011}
def gf(k):
    P=POLY[k]
    def mul(a,b):
        r=0
        for i in range(k):
            if b>>i&1: r^=a<<i
        for i in range(2*k-2,k-1,-1):
            if r>>i&1: r^=P<<(i-k)
        return r
    return mul
def run(n):
    k=n-1; Q=1<<k; mul=gf(k)
    m2=lambda x: x   # any invertible F2-linear map; identity
    # vectors: (x,y) in F_Q^2 encoded as int x | y<<k ; maps as functions -> matrices over F2 of size 2k
    def mat(f):
        cols=[]
        for j in range(2*k):
            v=1<<j; x=v&(Q-1); y=v>>k
            X,Y=f(x,y); cols.append([(X>>i)&1 for i in range(k)]+[(Y>>i)&1 for i in range(k)])
        return np.array(cols).T
    t0=mat(lambda x,y:(y,0))
    L=lambda a: mat(lambda x,y:(mul(a,x), mul(a,y)^mul(mul(a,a),x)))
    M=mat(lambda x,y:(y, m2(x)))
    basis=[L(1<<i) for i in range(k)]+[M]
    def rank2(Mx):
        Mx=Mx.copy()%2; r=0; rows,cols=Mx.shape
        for c in range(cols):
            p=[i for i in range(r,rows) if Mx[i,c]]
            if not p: continue
            Mx[[r,p[0]]]=Mx[[p[0],r]]
            for i in range(rows):
                if i!=r and Mx[i,c]: Mx[i]^=Mx[r]
            r+=1
        return r
    Sel=[]
    allinv=True
    for c in itertools.product((0,1),repeat=n):
        E=sum(ci*b for ci,b in zip(c,basis))%2 if any(c) else np.zeros((2*k,2*k),int)
        Sel.append(E)
        if any(c) and rank2(E)<2*k: allinv=False
    ginS=any((t0==E).all() for E in Sel)
    Sx_ok=True
    for xv in itertools.product((0,1),repeat=2*k):
        xv=np.array(xv); gx=t0@xv%2
        if not any(((E@xv)%2==gx).all() for E in Sel): Sx_ok=False;break
    print('n',n,'size',2*k,'dim S',n,'all nonzero invertible',allinv,'g in S',ginS,'g x in S x for all x',Sx_ok)
for n in range(2,7): run(n)
