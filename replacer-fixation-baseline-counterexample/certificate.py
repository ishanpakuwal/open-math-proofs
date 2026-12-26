# Exact certificates: rho_R(G,r) > (1-1/r)/(1-r^-N) for the prism C3xK2 (N=6) and a 7-vertex 4-regular graph.
from fractions import Fraction as Fr
import networkx as nx
from exact import rho_exact, base
from lead import lead
P=nx.convert_node_labels_to_integers(nx.circular_ladder_graph(3))
H=nx.Graph([(0,1),(0,2),(0,5),(0,6),(1,2),(1,3),(1,6),(2,3),(2,4),(3,4),(3,5),(4,5),(4,6),(5,6)])  # complement of C7
print('leading coefficients: prism',lead(P),' C7-complement',lead(H))
for name,G,N,rs in [('prism',P,6,[Fr(1,10**6),Fr(1,1000),Fr(1,200),Fr(1,150),Fr(1,120)]),('C7-complement',H,7,[Fr(1,10**4)])]:
    for r in rs:
        q=rho_exact(G,r); bl=base(r,N)
        print(name,'r =',r,' rho > baseline:',q>bl,' ratio =',float(q/bl),flush=True)
