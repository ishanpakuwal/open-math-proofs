"""Numerical checks for: every tree in T(4k+2) (Zhang-Lin) has -1 as a SIMPLE distance eigenvalue.
Checks, for random members: Graham-Lovasz inverse, dim ker(L-2I)=1, tau.z=0, F=tau.y=-1, mult_D(-1)=1."""
import numpy as np, networkx as nx, random
random.seed(1)
def attach(T):
    m=T.number_of_nodes(); v=random.choice(list(T.nodes()))
    T.add_edges_from([(v,m),(m,m+1),(m+1,m+2),(m+2,m+3)])
bad=0
for trial in range(400):
    T=nx.path_graph(2)
    for _ in range(random.randint(0,12)): attach(T)
    n=T.number_of_nodes(); D=np.array(nx.floyd_warshall_numpy(T,nodelist=range(n)),float)
    A=nx.to_numpy_array(T,nodelist=range(n)); L=np.diag(A.sum(1))-A; tau=2-L.diagonal()
    Dinv=-0.5*L+np.outer(tau,tau)/(2*(n-1))
    assert np.allclose(D@Dinv,np.eye(n))
    w,V=np.linalg.eigh(L-2*np.eye(n)); K=V[:,abs(w)<1e-8]
    assert K.shape[1]==1
    z=K[:,0]; assert abs(tau@z)<1e-8
    y=np.linalg.lstsq(L-2*np.eye(n),tau,rcond=None)[0]
    assert np.allclose((L-2*np.eye(n))@y,tau)
    F=tau@y; assert abs(F+1)<1e-7, F
    ev=np.linalg.eigvalsh(D); m=int(np.sum(abs(ev+1)<1e-7)); assert m==1
print("all 400 random trees passed; max n =",n)

# The Lean file builds D recursively: d(i,a_k)=d(i,v)+k+1, d(a_k,a_l)=|k-l|.
# Check this recursion against true graph distances, and the identities LD = tau 1^T - 2I, D tau = (n-1)1.
for trial in range(200):
    T=nx.path_graph(2); D=np.array([[0,1],[1,0]],float)
    for _ in range(random.randint(0,10)):
        m=T.number_of_nodes(); v=random.randrange(m)
        T.add_edges_from([(v,m),(m,m+1),(m+1,m+2),(m+2,m+3)])
        Dn=np.zeros((m+4,m+4)); Dn[:m,:m]=D
        for k in range(4):
            Dn[:m,m+k]=D[:,v]+k+1; Dn[m+k,:m]=D[:,v]+k+1
            for l in range(4): Dn[m+k,m+l]=abs(k-l)
        D=Dn
    n=T.number_of_nodes()
    assert np.array_equal(D,np.array(nx.floyd_warshall_numpy(T,nodelist=range(n))))
    A=nx.to_numpy_array(T,nodelist=range(n)); L=np.diag(A.sum(1))-A; tau=2-A.sum(1)
    assert np.allclose(L@D,np.outer(tau,np.ones(n))-2*np.eye(n)) and np.allclose(D@tau,(n-1)*np.ones(n))
print("recursive distance matrix and LD, D tau identities checked on 200 random trees")
