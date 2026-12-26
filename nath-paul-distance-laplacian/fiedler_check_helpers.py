import sys, numpy as np, networkx as nx
def ok(T,f,tol=1e-7):
    # Fiedler-like: either char edge or char vertex, monotone along paths away.
    n=len(f)
    z=[v for v in T if abs(f[v])<tol]
    def mono_from(root, block, sign):
        # values strictly increase in |.| along paths away from root avoiding block (all same sign)
        for u,w in nx.bfs_edges(T.subgraph([x for x in T if x!=block]), root):
            pass
        return True
    # generic test: for each edge (u,w) with BFS orientation away from the "center",
    # check: there is an edge or vertex c s.t. |f| strictly increases moving away from c, signs constant on each branch
    for u,w in T.edges():
        if f[u]*f[w]<-tol*tol or (abs(f[u])>tol and abs(f[w])>tol and f[u]*f[w]<0):
            cands=[('e',u,w)]; break
    else:
        cands=[('v',v) for v in z]
    for c in cands:
        if c[0]=='e':
            H=T.copy(); H.remove_edge(c[1],c[2]); roots=[c[1],c[2]]
        else:
            H=T.copy(); roots=[c[1]]
        good=True
        for r in roots:
            for a,b in nx.bfs_edges(H,r):
                if c[0]=='v' and a==r:
                    if abs(f[b])<tol: continue  # identically zero branch allowed
                if c[0]=='v' and abs(f[a])<tol and a!=r:
                    if abs(f[b])>tol: good=False
                    continue
                if not (abs(f[b])>abs(f[a])+tol and (f[a]*f[b]>0 or abs(f[a])<tol)): good=False
        if good: return True
    return False
if __name__=='__main__':
    cnt=bad=0
    for line in sys.stdin:
        T=nx.from_sparse6_bytes(line.strip().encode()); n=T.number_of_nodes()
        D=np.array(nx.floyd_warshall_numpy(T,nodelist=range(n)))
        DL=np.diag(D.sum(1))-D
        w,V=np.linalg.eigh(DL)
        if w[-1]-w[-2]<1e-8: print("multiple",line.strip()); 
        f=V[:,-1]; cnt+=1
        if not ok(T,f): bad+=1; print("BAD",line.strip(), np.round(f,4))
    print(cnt,bad)
