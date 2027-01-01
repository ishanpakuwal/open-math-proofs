import itertools, math, sys
def allowed(pi,b):
    n=len(pi)
    # enumerate cylinders: x in [lo,hi), T^i x = b^i x - c_i ; keep list of (lo,hi,coefs)
    cyl=[(0.0,1.0,[(1.0,0.0)])]   # T^0 x = 1*x - 0
    for i in range(1,n):
        new=[]
        for lo,hi,co in cyl:
            a,c=co[-1]   # y = a x - c on [lo,hi)
            ylo,yhi=a*lo-c,a*hi-c
            dlo=math.floor(b*ylo); dhi=math.ceil(b*yhi)-1
            for d in range(dlo,dhi+1):
                # b y - d in [0,1): y in [d/b,(d+1)/b)
                l=max(lo,(d/b+c)/a); h=min(hi,((d+1)/b+c)/a)
                if h-l>1e-14: new.append((l,h,co+[(a*b,c*b+d)]))
        cyl=new
    for lo,hi,co in cyl:
        # need T^{i} < T^{j} when pi[i]<pi[j]; consecutive in pi order
        order=sorted(range(n),key=lambda i:pi[i])
        L,H=lo,hi; ok=True
        for s,t in zip(order,order[1:]):
            a1,c1=co[s];a2,c2=co[t]   # a1 x - c1 < a2 x - c2  -> (a1-a2)x < c1-c2
            A=a1-a2; C=c1-c2
            if abs(A)<1e-15:
                if not (0<C-0 and False) and not (-c1 < -c2): ok=False;break
                continue
            r=C/A
            if A>0: H=min(H,r)
            else: L=max(L,r)
            if H-L<=1e-13: ok=False;break
        if ok and H-L>1e-13: return True
    return False
def B(pi):
    n=len(pi)
    if allowed(pi,1.0000001) and allowed(pi,1.001) and allowed(pi,1.01): return 1.0
    lo,hi=1.0,float(n)
    while not allowed(pi,hi): hi*=1.5
    for _ in range(45):
        m=(lo+hi)/2
        if allowed(pi,m): hi=m
        else: lo=m
    return hi
if __name__=='__main__':
    n=int(sys.argv[1])
    vals={}
    for p in itertools.permutations(range(n)):
        v=round(B(p),7); vals.setdefault(v,[]).append(''.join(str(i+1) for i in p))
    for v in sorted(vals): print(v,len(vals[v]),vals[v][:3])
