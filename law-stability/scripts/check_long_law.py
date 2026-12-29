"""Independent check of the 42-operation law and its near models (no dependencies)."""
import random
random.seed(5)
def chain(H):
    P=4; b=[[1,2,3,0]]; col=[1,0,1,0]
    for _ in range(H):
        B=b[-1]; inv=[0]*P
        for i,v in enumerate(B): inv[v]=i
        new=[0]*(2*P)                      # point (p,e) is p+P*e
        for p in range(P):
            if col[p]: new[p]=B[p]; new[p+P]=B[B[B[p]]]+P
            else: new[p]=inv[p]+P; new[p+P]=inv[p]
        b=[[x[p] for p in range(P)]+[x[p]+P for p in range(P)] for x in b]+[new]
        col=col*2; P*=2
    return P,b
def T(f,y,z):
    a=y; bb=f(a,z); c=f(bb,z); d=f(c,z); return a,bb,c,d
def law(f,x,w,y,z):
    a,b,c,d=T(f,y,z); r=f(f(x,w),w)
    for t in (b,c,a,d,a,d,c,b,d,a,d,a,d,a,d,a): r=f(r,t)
    return r
def show(op=lambda s,t:'('+s+'◇'+t+')'): return law(op,'x','w','y','z')
s=show(); print("operations",s.count('◇'),"variables",sorted(set(s)&set('xwyz'))); assert s.count('◇')==42
for H in (1,2,4,7):
    P,b=chain(H); L=H+1; inv=[[0]*P for _ in b]
    for h in range(L):
        assert sorted(b[h])==list(range(P))
        for i,v in enumerate(b[h]): inv[h][v]=i
    for h in range(H):
        B,C=b[h],b[h+1]
        assert all(C[C[C[C[p]]]]==B[B[p]] and B[C[C[p]]]!=C[C[B[p]]] for p in range(P))
    def act(j,u):
        h,p,s=u
        if j==0: return (h,inv[h][p],0) if s else (h,b[h][p],1)
        if j==1: return ((1-h)%L,p,1-s)
        if j==2: return ((-h)%L,p,1-s)
        if j==3: return (h,p,1-s)
        return u
    f=lambda x,y:(act(y[1],x[0]),(x[1]+1)%9)
    rnd=lambda:((random.randrange(L),random.randrange(P),random.randrange(2)),random.randrange(9))
    N=60000; bad=0
    for _ in range(N):
        v=[rnd() for _ in range(4)]
        if law(f,*v)!=v[0]: bad+=1; assert v[0][0][0]==0
    # commutator word on locations: fixes a point only at level 0
    def go(w,u):
        for j in reversed(w): u=act(j,u)
        return u
    A=[2,1];Ai=[1,2];B=[3,0];Bi=[0,3]
    X=Ai+B+A; Xi=Ai+Bi+A
    com=X+B*2+Xi+Bi*2
    fixed=[u for u in ((h,p,s) for h in range(L) for p in range(P) for s in (0,1)) if go(com,u)==u]
    assert all(u[0]==0 for u in fixed)
    print("H",H,"size",L*P*2*9,"violation rate",bad/N,"bound",1/L,"; word of length",len(com),"fixes",len(fixed),"points, all at level 0")
