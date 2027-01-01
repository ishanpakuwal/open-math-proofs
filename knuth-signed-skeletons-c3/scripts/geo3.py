import numpy as np, ast, sys, itertools
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 1)
def load():
    systems=[];g=None
    for line in open('surv12.txt'):
        if line.startswith('12'): g=line.split()[1]
        elif line.strip(): systems.append((g,ast.literal_eval(line.strip())))
    return systems
def seg_poly_line(P2,L0,Ld):
    # polygon P2 (k x2) in plane coords; line L0+t*Ld ; return sorted intersection params intervals inside polygon
    ts=[]
    k=len(P2)
    for i in range(k):
        a=P2[i];b=P2[(i+1)%k]
        d=b-a
        M=np.array([[Ld[0],-d[0]],[Ld[1],-d[1]]])
        if abs(np.linalg.det(M))<1e-12: continue
        t,s=np.linalg.solve(M,a-L0)
        if 0<=s<1: ts.append(t)
    ts.sort()
    return [(ts[i],ts[i+1]) for i in range(0,len(ts)-1,2)]
def simple(P2):
    k=len(P2)
    def inter(p1,p2,p3,p4):
        def o(a,b,c): return np.sign((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))
        return o(p1,p2,p3)*o(p1,p2,p4)<0 and o(p3,p4,p1)*o(p3,p4,p2)<0
    for i in range(k):
        for j in range(i+2,k):
            if i==0 and j==k-1: continue
            if inter(P2[i],P2[(i+1)%k],P2[j],P2[(j+1)%k]): return False
    return True
def test(faces,planes):
    nf=len(faces)
    vf={}
    for f,c in enumerate(faces):
        for v in c: vf.setdefault(v,[]).append(f)
    X={}
    for v,fs in vf.items():
        A=np.array([planes[f][0] for f in fs]); d=np.array([planes[f][1] for f in fs])
        if abs(np.linalg.det(A))<1e-6: return None
        X[v]=np.linalg.solve(A,d)
    pts=np.array(list(X.values()))
    if min(np.linalg.norm(a-b) for a,b in itertools.combinations(pts,2))<1e-3: return None
    # 2D coords per face
    P2={}; basis={}
    for f,c in enumerate(faces):
        n=planes[f][0]; u=np.cross(n,[1,0,0]) if abs(n[0])<0.9 else np.cross(n,[0,1,0]); u/=np.linalg.norm(u); w=np.cross(n,u)
        basis[f]=(u,w)
        P2[f]=np.array([[X[v]@u,X[v]@w] for v in c])
        if not simple(P2[f]): return False
    def pip(pt2,poly):
        x,y=pt2; inside=False; k=len(poly)
        for i in range(k):
            x1,y1=poly[i]; x2,y2=poly[(i+1)%k]
            if (y1>y)!=(y2>y):
                xi=x1+(y-y1)*(x2-x1)/(y2-y1)
                if xi>x: inside=not inside
        return inside
    def mindist_boundary(pt2,poly):
        k=len(poly); m=1e9
        for i in range(k):
            a=poly[i]; b=poly[(i+1)%k]; d=b-a
            t=np.clip((pt2-a)@d/(d@d),0,1); m=min(m,np.linalg.norm(pt2-(a+t*d)))
        return m
    for f in range(nf):
        for g in range(nf):
            if f==g: continue
            n,d=planes[g]; u,w=basis[g]
            c=faces[f]
            for i in range(len(c)):
                p,q=X[c[i]],X[c[(i+1)%len(c)]]
                sp,sq=p@n-d,q@n-d
                if abs(sp)<1e-9 and abs(sq)<1e-9: continue
                if sp*sq>0: continue
                if abs(sp)<1e-9 or abs(sq)<1e-9:
                    # touches plane at an endpoint: allowed only if that endpoint is a vertex of g
                    v=c[i] if abs(sp)<1e-9 else c[(i+1)%len(c)]
                    if v in faces[g]: continue
                    t=0.0 if abs(sp)<1e-9 else 1.0
                else:
                    t=sp/(sp-sq)
                x=p+t*(q-p); pt2=np.array([x@u,x@w])
                if mindist_boundary(pt2,P2[g])<1e-9: return False
                if pip(pt2,P2[g]): return False
    # overlap along the common line of two faces
    for f,g in itertools.combinations(range(nf),2):
        n1,d1=planes[f];n2,d2=planes[g]; Ld=np.cross(n1,n2); nL=np.linalg.norm(Ld)
        if nL<1e-9: continue
        Ld=Ld/nL; L0=np.linalg.solve(np.array([n1,n2,Ld]),[d1,d2,0])
        ts=[]
        for h in (f,g):
            o=g if h==f else f; n,d=planes[o]; c=faces[h]
            for i in range(len(c)):
                p,q=X[c[i]],X[c[(i+1)%len(c)]]; sp,sq=p@n-d,q@n-d
                if abs(sp)<1e-9: ts.append((p-L0)@Ld)
                if sp*sq<0: x=p+sp/(sp-sq)*(q-p); ts.append((x-L0)@Ld)
        ts=sorted(set(round(t,9) for t in ts))
        sh=[(X[a],X[b]) for a,b in (tuple(e) for e in set(frozenset((faces[f][i],faces[f][(i+1)%len(faces[f])])) for i in range(len(faces[f]))) & set(frozenset((faces[g][i],faces[g][(i+1)%len(faces[g])])) for i in range(len(faces[g]))))]
        for t1,t2 in zip(ts,ts[1:]):
            x=L0+(t1+t2)/2*Ld
            if any(np.linalg.norm(np.cross(b-a,x-a))<1e-7*np.linalg.norm(b-a) and (x-a)@(b-a)>0 and (x-b)@(a-b)>0 for a,b in sh): continue
            if all(pip(np.array([x@basis[h][0],x@basis[h][1]]),P2[h]) for h in (f,g)): return False
    return True
systems=load()
N=int(sys.argv[1])
for idx,(g,faces) in enumerate(systems):
    cnt=0;deg=0
    for it in range(N):
        planes=[]
        for f in range(len(faces)):
            n=rng.normal(size=3); n/=np.linalg.norm(n); planes.append((n,rng.normal()))
        r=test(faces,planes)
        if r is None: deg+=1
        elif r: cnt+=1; print("FOUND",idx,g,[ (list(p[0]),p[1]) for p in planes]); break
    print(idx,g,"samples",N,"found",cnt,"degenerate",deg,flush=True)
