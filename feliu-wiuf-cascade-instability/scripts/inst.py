import mpmath as mp
mp.mp.dps=80
names=['u','W','c1','p','b2','c2','q','r','sg','g1','t','ta','g2']
ex=[-3,-5,-3,0,-5,0,5,0,-5,-3,5,5,-5]
def J(v):
    u,W,c1,p,b2,c2,q,r,sg,g1,t,ta,g2=v; k2=b2+c2
    return mp.matrix([[-u-W-c1,-u,-u,0,-u,0],[0,-p-k2,q,-p,0,-p],[c1,p+k2,-r-q,p,sg,p],[0,c2,0,-t,0,ta],[0,0,r,0,-sg-g1,0],[0,0,0,t,0,-ta-g2]])
for T in [2,3,5,10,20,50]:
    v=[mp.mpf(T)**(mp.mpf(e)/5) for e in ex]
    ev=mp.eig(J(v))[0]
    mx=max(ev,key=lambda z:z.real)
    print(T, mp.nstr(mx,8))
import pickle
P,C,posmask,posidx,negi,cands=pickle.load(open('cands.pkl','rb'))
import numpy as np
w=np.array(ex)/5
vals=P@w
print('max pos', vals[posmask].max(), 'max neg', vals[~posmask].max())
top=vals.max(); sel=np.where(vals>top-1e-9)[0]
print('top terms', [(dict((n,int(x)) for n,x in zip(names,P[i]) if x), int(C[i])) for i in sel])
def hur(v):
    M=J(v); cp=mp.matrix(7,1)
    # charpoly coefficients via eig
    ev=mp.eig(M)[0]
    co=[mp.mpf(1)]
    import itertools
    poly=[mp.mpc(1)]
    for l in ev:
        poly=[ (poly[i] if i<len(poly) else 0) - l*(poly[i-1] if i>=1 else 0) for i in range(len(poly)+1)]
    a=[x.real for x in poly]
    H=mp.matrix(5,5)
    for i in range(5):
        for j in range(5):
            k=2*(j+1)-(i+1); H[i,j]=a[k] if 0<=k<=6 else 0
    return mp.det(H), max(e.real for e in ev)
for T in [10,1e3,1e5,1e8,1e12,1e20]:
    v=[mp.mpf(T)**(mp.mpf(e)/5) for e in ex]
    print(T, [mp.nstr(x,6) for x in hur(v)])
