from fractions import Fraction as Fr
import itertools
def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def solve3(N,d):
    D=det3(*N)
    if D==0: return None
    cols=[]
    for k in range(3):
        M=[list(r) for r in N]
        for i in range(3): M[i][k]=d[i]
        cols.append(Fr(det3(*M),D))
    return tuple(cols)
def orient(a,b,c):
    v=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    return (v>0)-(v<0)
def onseg(p,a,b):
    return orient(a,b,p)==0 and min(a[0],b[0])<=p[0]<=max(a[0],b[0]) and min(a[1],b[1])<=p[1]<=max(a[1],b[1])
def seg_inter(a,b,c,d):
    o1,o2,o3,o4=orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b)
    if o1*o2<0 and o3*o4<0: return True
    return onseg(c,a,b) or onseg(d,a,b) or onseg(a,c,d) or onseg(b,c,d)
def simple(P):
    k=len(P)
    if len(set(P))<k: return False
    for i in range(k):
        for j in range(i+1,k):
            if j==i+1 or (i==0 and j==k-1):
                # adjacent edges: must meet only at shared vertex (no collinear overlap back-tracking)
                if j==i+1: a,b,c=P[i],P[i+1],P[(i+2)%k]
                else: a,b,c=P[k-1],P[0],P[1]
                if orient(a,b,c)==0 and ((c[0]-b[0])*(a[0]-b[0])+(c[1]-b[1])*(a[1]-b[1]))>0: return False
                continue
            if seg_inter(P[i],P[(i+1)%k],P[j],P[(j+1)%k]): return False
    return True
def inpoly(p,P):
    # closed polygon membership: 1 interior, 0 boundary, -1 outside
    k=len(P)
    for i in range(k):
        if onseg(p,P[i],P[(i+1)%k]): return 0
    inside=False
    for i in range(k):
        a,b=P[i],P[(i+1)%k]
        if (a[1]>p[1])!=(b[1]>p[1]):
            x=a[0]+(p[1]-a[1])*(b[0]-a[0])/(b[1]-a[1])
            if x>p[0]: inside=not inside
    return 1 if inside else -1
def realize(faces,planes):
    """planes: list of (n(3 ints), d int) ; returns vertex coords or None"""
    vf={}
    for f,c in enumerate(faces):
        for v in c: vf.setdefault(v,[]).append(f)
    X={}
    for v,fs in vf.items():
        if len(fs)!=3: return None
        s=solve3([planes[f][0] for f in fs],[planes[f][1] for f in fs])
        if s is None: return None
        X[v]=s
    if len(set(X.values()))<len(X): return None
    return X
def proj(n):
    k=max(range(3),key=lambda i:abs(n[i]))
    keep=[i for i in range(3) if i!=k]
    return lambda x:(x[keep[0]],x[keep[1]])
def embedded(faces,planes,groups=None):
    """groups: list of lists of cycle indices forming one face (default each cycle its own face)"""
    X=realize(faces,planes)
    if X is None: return None
    nf=len(faces)
    if groups is None: groups=[[i] for i in range(nf)]
    P2={}; pr={}
    for f,c in enumerate(faces):
        pr[f]=proj(planes[f][0]); P2[f]=[pr[f](X[v]) for v in c]
        if not simple(P2[f]): return False
    # holed faces: cycles in one face must be disjoint and nested exactly once (outer contains others)
    gid={}
    for gi,gr in enumerate(groups):
        for f in gr: gid[f]=gi
        if len(gr)>1:
            for f,g in itertools.combinations(gr,2):
                for i in range(len(faces[f])):
                    for j in range(len(faces[g])):
                        if seg_inter(P2[f][i],P2[f][(i+1)%len(faces[f])],P2[g][j],P2[g][(j+1)%len(faces[g])]): return False
            # one outer containing all others; others mutually outside
            outer=[f for f in gr if all(inpoly(P2[g][0],P2[f])==1 for g in gr if g!=f)]
            if len(outer)!=1: return False
            inn=[f for f in gr if f!=outer[0]]
            for f,g in itertools.combinations(inn,2):
                if inpoly(P2[f][0],P2[g])!=-1 or inpoly(P2[g][0],P2[f])!=-1: return False
    def member(gi,x):
        # point x (3D, on the face plane) in the closed face region of group gi
        gr=groups[gi]
        if len(gr)==1: return inpoly(pr[gr[0]](x),P2[gr[0]])>=0
        outer=[f for f in gr if all(inpoly(P2[g][0],P2[f])==1 for g in gr if g!=f)][0]
        if inpoly(pr[outer](x),P2[outer])<0: return False
        for f in gr:
            if f!=outer and inpoly(pr[f](x),P2[f])==1: return False
        return True
    E={f:set(frozenset((c[i],c[(i+1)%len(c)])) for i in range(len(c))) for f,c in enumerate(faces)}
    for gi,gj in itertools.combinations(range(len(groups)),2):
        fi=groups[gi][0]; fj=groups[gj][0]
        n1,d1=planes[fi]; n2,d2=planes[fj]
        Ld=(n1[1]*n2[2]-n1[2]*n2[1], n1[2]*n2[0]-n1[0]*n2[2], n1[0]*n2[1]-n1[1]*n2[0])
        if Ld==(0,0,0):
            same=all(n1[i]*d2==n2[i]*d1 for i in range(3))
            if not same: continue  # parallel distinct planes: disjoint
            for f in groups[gi]:
                for g in groups[gj]:
                    a,b=faces[f],faces[g]
                    for i in range(len(a)):
                        for j in range(len(b)):
                            if seg_inter(P2[f][i],P2[f][(i+1)%len(a)],P2[g][j],P2[g][(j+1)%len(b)]): return False
            if member(gi,X[faces[groups[gj][0]][0]]) or member(gj,X[faces[groups[gi][0]][0]]): return False
            continue
        L0=solve3([n1,n2,Ld],[d1,d2,0])
        pt=lambda t:tuple(L0[i]+t*Ld[i] for i in range(3))
        ts=set()
        for f in groups[gi]+groups[gj]:
            o=fj if f in groups[gi] else fi
            n,d=planes[o]; c=faces[f]
            for i in range(len(c)):
                p,q=X[c[i]],X[c[(i+1)%len(c)]]
                sp=sum(n[k]*p[k] for k in range(3))-d; sq=sum(n[k]*q[k] for k in range(3))-d
                LL=sum(Ld[k]*Ld[k] for k in range(3))
                if sp==0: ts.add(sum((p[k]-L0[k])*Ld[k] for k in range(3))/LL)
                if sp*sq<0:
                    x=tuple(p[k]+sp/(sp-sq)*(q[k]-p[k]) for k in range(3)); ts.add(sum((x[k]-L0[k])*Ld[k] for k in range(3))/LL)
        ts=sorted(ts)
        shared=[]
        for f in groups[gi]:
            for g in groups[gj]:
                for e in E[f]&E[g]:
                    a,b=tuple(e); shared.append((X[a],X[b]))
        def inshared(x):
            for a,b in shared:
                # x on segment ab (collinear assumed since on L)
                if all(min(a[k],b[k])<=x[k]<=max(a[k],b[k]) for k in range(3)):
                    # check collinear
                    u=[b[k]-a[k] for k in range(3)]; w=[x[k]-a[k] for k in range(3)]
                    if u[1]*w[2]-u[2]*w[1]==0 and u[2]*w[0]-u[0]*w[2]==0 and u[0]*w[1]-u[1]*w[0]==0: return True
            return False
        cand=list(ts)+[(a+b)/2 for a,b in zip(ts,ts[1:])]
        for t in cand:
            x=pt(t)
            if member(gi,x) and member(gj,x) and not inshared(x): return False
    return True
