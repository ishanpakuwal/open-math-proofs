import networkx as nx, numpy as np, itertools, sys
def subdiv(G,k):
    H=nx.Graph(); c=0
    for u,v in G.edges():
        prev=('o',u)
        for i in range(k):
            w=('s',c); c+=1; H.add_edge(prev,w); prev=w
        H.add_edge(prev,('o',v))
    return H
def ntgap(H):
    nodes=list(H); n=len(nodes); D=np.array(nx.floyd_warshall_numpy(H,nodelist=nodes))
    P=np.eye(n)-np.ones((n,n))/n
    ev=np.linalg.eigvalsh(P@D@P)
    return ev[-1]
if __name__=="__main__":
  tests={'K23':nx.complete_bipartite_graph(2,3),'K4':nx.complete_graph(4),'K33':nx.complete_bipartite_graph(3,3),'K5':nx.complete_graph(5),'Petersen':nx.petersen_graph(),'prism':nx.circular_ladder_graph(3),'cube':nx.hypercube_graph(3),'W5':nx.wheel_graph(6)}
  for name,G in tests.items():
      print(name,[ (k,round(ntgap(subdiv(G,k)),4)) for k in range(0,6)])
