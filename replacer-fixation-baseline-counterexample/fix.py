import numpy as np, networkx as nx, sys
def rho(G,r):
    N=G.number_of_nodes(); nb=[list(G[v]) for v in range(N)]
    S=1<<N; full=S-1
    A=np.zeros((S,S)); b=np.zeros(S)
    for s in range(S):
        if s==0 or s==full: A[s,s]=1; b[s]=1.0 if s==full else 0; continue
        k=bin(s).count('1'); F=r*k+(N-k)
        A[s,s]=1
        for u in range(N):
            iu=(s>>u)&1; w=(r if iu else 1)/F
            opp=[v for v in nb[u] if ((s>>v)&1)!=iu]
            if not opp: continue
            for v in opp:
                t= s|(1<<v) if iu else s&~(1<<v)
                A[s,t]-=w/len(opp)
                A[s,s]+=0  # wasted moves handled by normalization below
        # normalize: condition on a state change
        tot=-(A[s].sum()-1)
        A[s]/=tot; A[s,s]=1
        # (rows: x_s - sum P(s->t|change) x_t = 0)
    x=np.linalg.solve(A,b)
    return np.mean([x[1<<v] for v in range(N)])
def base(r,N): return 1/N if r==1 else (1-1/r)/(1-r**(-N))
if __name__=='__main__':
    rs=[0.05,0.1,0.2,0.3,0.5,0.7,0.9,1.1,1.3,1.5,1.7,1.9]
    worst={}
    for G in nx.graph_atlas_g()[1:]:
        N=G.number_of_nodes()
        if N<3 or not nx.is_connected(G): continue
        G=nx.convert_node_labels_to_integers(G)
        for r in rs:
            q=rho(G,r)/base(r,N)
            if q>worst.get((N,r),(0,))[0]: worst[(N,r)]=(q,sorted(d for _,d in G.degree()))
    for k in sorted(worst): print(k,worst[k])
