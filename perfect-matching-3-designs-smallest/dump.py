import sys,json,numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
exec(open('orb.py').read().split('if __name__')[0])
def build(N,gens):
    pts=list(range(N))
    M=[canon_m(m) for m in matchings(pts)]
    morb,mreps=orbits(M,gens,act)
    T=sorted({tuple(sorted(t)) for m in M for t in itertools.combinations(m,3)})
    torb,treps=orbits(T,gens,lambda g,t: canon_m([(g[a],g[b]) for a,b in t]))
    tid={t:i for i,t in enumerate(treps)}
    A=np.zeros((len(treps),len(mreps)))
    for mi,m in enumerate(M):
        for t in itertools.combinations(m,3):
            if t in tid: A[tid[t],morb[mi]]+=1
    return M,morb,A
q=int(sys.argv[1]); which=sys.argv[2]; c=int(sys.argv[3]); out=sys.argv[4]
G,Gpsl=pgl(q); t,mul,inv=G
gens={'AGL':[t,mul],'PGL':G}[which]
M,morb,A=build(q+1,gens)
K=A.shape[1]
res=milp(c=np.zeros(K),constraints=[LinearConstraint(A,c,c)],integrality=np.ones(K),bounds=Bounds(0,1),options={"time_limit":600})
assert res.status==0
x=np.round(res.x).astype(int)
D=[m for mi,m in enumerate(M) if x[morb[mi]]]
json.dump({"points":q+1,"index":c,"group":which+"(1,%d)"%q if which=='AGL' else "PGL(2,%d)"%q,"matchings":D},open(out,'w'))
print("wrote",len(D),"matchings")
