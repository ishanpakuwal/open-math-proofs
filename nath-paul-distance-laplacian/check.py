"""Checks for the Nath-Paul conjecture proof (top eigenvector of the distance Laplacian of a tree).
For every tree with n <= N (nauty-gentreeg): every eigenvector of lambda_max (random combinations
when the eigenvalue is multiple) satisfies Fiedler's Case (i) or (ii); plus the identities used:
lambda >= t_u * n/(n-1), and Q_B f_B = g_p 1 on every branch B."""
import sys, subprocess, numpy as np, networkx as nx
sys.path.insert(0, __file__.rsplit('/',1)[0])
from fiedler_check_helpers import ok
rng=np.random.default_rng(0)
N=int(sys.argv[1]) if len(sys.argv)>1 else 12
for n in range(3,N+1):
    out=subprocess.run(['nauty-gentreeg','-q',str(n)],capture_output=True,text=True).stdout.split()
    bad=0
    for s in out:
        T=nx.from_sparse6_bytes(s.encode())
        D=np.array(nx.floyd_warshall_numpy(T,nodelist=range(n))); t=D.sum(1)
        w,V=np.linalg.eigh(np.diag(t)-D); lam=w[-1]
        E=V[:,abs(w-lam)<1e-8]
        assert lam>=t.max()*n/(n-1)-1e-9
        for trial in range(1 if E.shape[1]==1 else 5):
            f=E@rng.standard_normal(E.shape[1]); f/=np.linalg.norm(f)
            if not ok(T,f): bad+=1
            g=(lam-t)*f
            for p,c in list(T.edges())+[(b,a) for a,b in T.edges()]:
                H=T.copy(); H.remove_edge(p,c); B=sorted(nx.node_connected_component(H,c))
                P={x:set(nx.shortest_path(T,c,x)) for x in B}
                M=np.array([[len(P[a]&P[b]) for b in B] for a in B],float)
                Q=np.diag([lam-t[x] for x in B])-2*M
                assert np.allclose(Q@f[B], g[p]*np.ones(len(B)),atol=1e-7)
    print(f"n={n}: {len(out)} trees, violations={bad}")
