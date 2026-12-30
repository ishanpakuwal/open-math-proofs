import networkx as nx, numpy as np, sys, pickle, time
from scipy.optimize import minimize
from fractions import Fraction as F
rng=np.random.default_rng(1)
def setup(T):
    c=max(T.nodes,key=T.degree)
    par={c:None}; order=[c]
    for u,v in nx.bfs_edges(T,c): par[v]=u; order.append(v)
    idx={v:i for i,v in enumerate(order)}
    n=len(order)
    # path matrix: pos_i = sum over edges e on path root->i of vec_e ; edge e indexed by child
    M=np.zeros((n,n))
    for v in order:
        w=v
        while par[w] is not None: M[idx[v],idx[w]]=1; w=par[w]
    nonadj=[(idx[a],idx[b]) for a in order for b in order if idx[a]<idx[b] and not T.has_edge(a,b)]
    return order,par,idx,M,np.array(nonadj)
def run(T,m2=1.21,tries=40):
    order,par,idx,M,NA=setup(T); n=len(order)
    I,J=NA[:,0],NA[:,1]
    def f(x):
        V=x.reshape(n,3); nr=np.linalg.norm(V,axis=1); nr[0]=1
        U=V/nr[:,None]; U[0]=0
        P=M@U; Dv=P[I]-P[J]; d2=(Dv**2).sum(1); s=np.maximum(0,m2-d2)
        val=(s**2).sum()
        gP=np.zeros((n,3)); g=(-4*s)[:,None]*Dv
        np.add.at(gP,I,g); np.add.at(gP,J,-g)
        gU=M.T@gP
        gV=(gU-(gU*U).sum(1)[:,None]*U)/nr[:,None]; gV[0]=0
        return val,gV.ravel()
    for t in range(tries):
        x=rng.normal(size=3*n)
        r=minimize(f,x,jac=True,method='L-BFGS-B',options={'maxiter':3000})
        if r.fun<1e-14:
            V=r.x.reshape(n,3); return order,par,idx,V/np.linalg.norm(V,axis=1)[:,None]
    return None
def ratunit(u,N=2000):
    # stereographic from pole opposite to largest |coordinate| sign; rational approx
    k=int(np.argmax(np.abs(u))); s=int(np.sign(u[k]))
    # map u -> (a,b) with u = (2a,2b,a^2+b^2-1)/(a^2+b^2+1) in rotated coords where axis k is 'z' with sign -s
    o=[i for i in range(3) if i!=k]
    z=-s*u[k]; a=u[o[0]]/(1-z); b=u[o[1]]/(1-z)
    a=F(round(a*N),N); b=F(round(b*N),N); q=a*a+b*b+1
    v=[None]*3; v[o[0]]=2*a/q; v[o[1]]=2*b/q; v[k]=-s*(a*a+b*b-1)/q
    return tuple(v)
def exact(T,sol):
    order,par,idx,U=sol
    pos={order[0]:(F(0),)*3}
    for v in order[1:]:
        d=ratunit(U[idx[v]]); assert sum(x*x for x in d)==1
        pos[v]=tuple(a+b for a,b in zip(pos[par[v]],d))
    for a in T.nodes:
        for b in T.nodes:
            if a<b:
                d2=sum((x-y)**2 for x,y in zip(pos[a],pos[b]))
                if T.has_edge(a,b): assert d2==1
                elif not d2>1: return None
    return pos
if __name__=='__main__':
    n=int(sys.argv[1]); res=[]; bad=[]; t=time.time()
    for k,T in enumerate(nx.nonisomorphic_trees(n)):
        sol=run(T); pos=exact(T,sol) if sol else None
        if pos is None: bad.append(k); print('FAIL',k,sorted(d for _,d in T.degree()),flush=True)
        res.append((nx.to_graph6_bytes(T,header=False).strip(),pos))
    print(n,len(res),'fail',len(bad),round(time.time()-t,1))
    pickle.dump(res,open(f'emb{n}.pkl','wb'))
