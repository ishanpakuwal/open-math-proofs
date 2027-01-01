import numpy as np,sys,itertools
from meas import *
H=np.array([val(m,x0) for m in M])
T=np.array([np.tile([1,0],6),np.tile([0,1],6),np.array([[-p[1],p[0]] for p in P]).flatten()],float).T
T=np.linalg.qr(T)[0]
D0=np.array([np.linalg.norm(x0[2*i:2*i+2]-x0[2*j:2*j+2]) for i in range(6) for j in range(i+1,6)])
SUBS=[()]+[S for k in (5,4,3,2) for S in itertools.combinations(range(6),k)]
LN={e:i for i,e in enumerate(itertools.combinations(range(6),2))}
def Ln(a,b): return LN[tuple(sorted((a,b)))]
def reduce(E,S):
    par=list(range(16))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for (a,b),k in LN.items():
        if a in S and b in S: par[f(k)]=f(15)
    keep=[]
    for i in E:
        m=M[i]
        if m[0]=='d': keep.append(i); continue
        u,v=(Ln(m[1],m[2]),Ln(m[1],m[3])) if m[0]=='a' else (Ln(m[1],m[2]),Ln(m[3],m[4]))
        if f(u)==f(v): continue
        par[f(u)]=f(v); keep.append(i)
    return keep
def attempt(ids,S,rng):
    free=[c for p in range(6) if p not in S for c in (2*p,2*p+1)]
    E=reduce([i for i in ids if any(p not in S for p in M[i][1:])],S)
    nu=len(free); gauge=(len(S)==0)
    neq=len(E)+(3 if gauge else 0)
    ns=nu-neq
    if ns<1: return None
    for eps in (0.003,0.001,0.0003,0.0001):
      for t in range(20):
        W=np.zeros((ns,12)); W[:,free]=rng.normal(size=(ns,nu)); W/= np.linalg.norm(W,axis=1)[:,None]
        tgt=np.zeros(ns); tgt[0]=eps
        x=x0+eps*W[0]
        ok=False
        for it in range(30):
            F=[val(M[i],x)-H[i] for i in E]
            if gauge: F+=list(T.T@(x-x0))
            F=np.array(F+list(W@(x-x0)-tgt))
            J=[grad(M[i],x) for i in E]
            if gauge: J+=list(T.T)
            J=np.array(J+list(W))[:,free]
            if np.abs(F).max()<1e-14: ok=True;break
            try: dx=np.linalg.solve(J,-F)
            except np.linalg.LinAlgError: break
            x=x.copy(); x[free]+=dx
            if np.abs(dx).max()>0.3: break
        if not ok: continue
        sv=np.linalg.svd(J,compute_uv=False)
        if sv[-1]<1e-5: continue
        D=np.array([np.linalg.norm(x[2*i:2*i+2]-x[2*j:2*j+2]) for i in range(6) for j in range(i+1,6)])
        if np.abs(D-D0).max()<1e-5: continue
        Xc=x.reshape(6,2); cm=min((Xc[(k+1)%6]-Xc[k])[0]*(Xc[(k+2)%6]-Xc[(k+1)%6])[1]-(Xc[(k+1)%6]-Xc[k])[1]*(Xc[(k+2)%6]-Xc[(k+1)%6])[0] for k in range(6))
        if cm<1e-3: continue
        return x
    return None
def find(ids,rng):
    for S in SUBS:
        x=attempt(ids,S,rng)
        if x is not None: return S,x
    return None,None
if __name__=='__main__':
    inp,k,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
    rng=np.random.default_rng(100+k)
    out=open(f'c4_{k}.txt','w');fail=open(f'f4_{k}.txt','w')
    for j,l in enumerate(open(inp)):
        if j%n!=k: continue
        ids=list(map(int,l.split()))
        S,x=find(ids,rng)
        if x is None: fail.write(l)
        else: out.write(' '.join(map(str,ids))+' | '+' '.join(map(str,S))+' | '+' '.join(repr(float(v)) for v in x)+'\n')
        out.flush();fail.flush()
