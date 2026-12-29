from subdivision_gap import subdiv, ntgap
import networkx as nx
for n in range(4,11):
    print('K',n,[round(ntgap(subdiv(nx.complete_graph(n),k)),4) for k in (2,3,4)])
for a,b in [(2,3),(2,5),(3,3),(4,4),(2,8)]:
    print('K',a,b,[round(ntgap(subdiv(nx.complete_bipartite_graph(a,b),k)),4) for k in (2,3,4)])
