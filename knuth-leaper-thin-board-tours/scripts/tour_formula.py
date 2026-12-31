def zu(xa,xb,y0,m): return [(xa if i%2==0 else xb, y0+i) for i in range(m)]
def zd(xa,xb,y0,m): return [(xa if i%2==0 else xb, y0-i) for i in range(m)]
def tour(k):
    q=2*k
    S2=[(i+1, 0 if i%2==0 else q) for i in range(q-1)]
    S7=[(5*q+i, 0 if i%2==0 else q) for i in range(q-1)]
    S9=[(6*q-2-i, q if i%2==0 else 0) for i in range(q-2)]
    S19=[(q-2-i, 0 if i%2==0 else q) for i in range(q-2)]
    V=lambda c: zd(3*q+c,2*q+c,q,2)+zd(q+c,c,q,q+1)+zu(2*q+c,3*q+c,1,q-2)+zd(4*q+c,5*q+c,q-1,q-1)+[(3*q+c,0)]
    W=lambda c: zd(2*q+c,q+c,q,2)+zd(c,q+c,q-2,q-2)+zu(2*q+c,3*q+c,2,q-2)+zd(4*q+c,5*q+c,q,q+1)+zd(3*q+c,2*q+c,1,2)
    VV=[p for i in range(q-2) for p in V(i+1)]
    WW=[p for i in range(q-2) for p in W(i+1)]
    L=(zu(0,q,0,q+1)+S2+zd(q,0,q,q+1)+zu(2*q,3*q,1,q)+zu(3*q-1,4*q-1,0,2)+zu(5*q-1,6*q-1,0,q+1)+S7
       +zd(6*q-1,5*q-1,q,q+1)+S9+zd(5*q,4*q,q,q)+[(3*q,0)]+VV+[(4*q-1,q)]+zu(4*q,5*q,0,q+1)
       +zu(4*q-1,3*q-1,0,q)+zd(2*q-1,q-1,q,q+1)+zd(2*q,3*q,q,q+1)+WW+zd(3*q-1,4*q-1,q,q-1)+zu(2*q-1,q-1,1,q)+S19)
    return L
def check(k):
    q=2*k; L=tour(k); n=12*k
    ok = len(L)==n*(q+1) and len(set(L))==len(L) and all(0<=x<n and 0<=y<=q for x,y in L)
    mv=lambda a,b: (abs(a[0]-b[0]),abs(a[1]-b[1])) in ((1,q),(q,1))
    ok = ok and all(mv(L[i],L[(i+1)%len(L)]) for i in range(len(L)))
    return ok
print([ (k,check(k)) for k in range(3,25)])
