import sys, itertools, networkx as nx
from fractions import Fraction as F
sys.argv=['','3','2,2,2','2/5']
exec(open('sj.py').read().split("k=int(sys.argv[1])")[0])
g='HEhethk'; G=nx.from_graph6_bytes(g.encode()); n=9; adj=[sorted(G[v]) for v in range(n)]
print(sorted(G.edges()))
k=3
def cyc(tau,counts=(2,2,2)):
    seq=[]
    for t,c in enumerate(counts): seq+=[t]*c
    seq+=[-1]*(n-len(seq))
    D=nx.DiGraph()
    for s in set(itertools.permutations(seq)):
        for t in succ(adj,s,k,tau): D.add_edge(s,t)
    try: return nx.find_cycle(D)
    except nx.NetworkXNoCycle: return None
for tau in [F(1,4)+F(1,100),F(3,10),F(1,3),F(1,3)+F(1,100),F(2,5),F(49,100),F(1,2)]:
    c=cyc(tau); print(tau, None if c is None else len(c))
c=cyc(F(2,5))
for a,b in c: print(a,'->',b)
