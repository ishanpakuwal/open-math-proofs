# exact rational fixation probabilities (Fractions + Gaussian elimination)
from fractions import Fraction as Fr
import networkx as nx
def solve(M,b):
    n=len(b)
    for i in range(n):
        p=next(j for j in range(i,n) if M[j][i]!=0); M[i],M[p]=M[p],M[i]; b[i],b[p]=b[p],b[i]
        inv=1/M[i][i]; Mi=M[i]
        for j in range(n):
            if j!=i and M[j][i]!=0:
                f=M[j][i]*inv; Mj=M[j]
                for k in range(i,n):
                    if Mi[k]!=0: Mj[k]-=f*Mi[k]
                b[j]-=f*b[i]
    return [b[i]/M[i][i] for i in range(n)]
def rho_exact(G,r):
    N=G.number_of_nodes(); nb=[list(G[v]) for v in range(N)]; S=1<<N; full=S-1
    M=[[Fr(0)]*S for _ in range(S)]; b=[Fr(0)]*S
    for s in range(S):
        M[s][s]=Fr(1)
        if s in (0,full): b[s]=Fr(1 if s==full else 0); continue
        k=bin(s).count('1'); F=r*k+(N-k); row={}
        for u in range(N):
            iu=(s>>u)&1; w=(r if iu else 1)/F
            opp=[v for v in nb[u] if ((s>>v)&1)!=iu]
            for v in opp:
                t= s|(1<<v) if iu else s&~(1<<v)
                row[t]=row.get(t,0)+w/len(opp)
        tot=sum(row.values())
        for t,w in row.items(): M[s][t]-=w/tot
    x=solve(M,b)
    return sum(x[1<<v] for v in range(N))/N
def base(r,N): return (1-1/r)/(1-r**(-N))
if __name__=='__main__':
    for name,G in [('K33',nx.complete_bipartite_graph(3,3)),('prism',nx.circular_ladder_graph(3)),('C6',nx.cycle_graph(6))]:
        G=nx.convert_node_labels_to_integers(G)
        for r in (Fr(1,100),Fr(1,1000)):
            q=rho_exact(G,r)/base(r,6); print(name,r,float(q),flush=True)
