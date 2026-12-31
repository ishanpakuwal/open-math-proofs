import networkx as nx, numpy as np, sympy as sp, subprocess, sys
exec(open(__file__.replace('search_geng.py','search_atlas.py')).read().split('G=graph_atlas_g()')[0])
from collections import defaultdict
n=int(sys.argv[1])
out=subprocess.run(['nauty-geng','-c','-q',str(n)],capture_output=True,text=True).stdout.split()
D=defaultdict(list)
for s in out:
    g=nx.from_graph6_bytes(s.encode()); A=nx.to_numpy_array(g)
    D[refined(A)].append(g)
best=[]
for k,L in D.items():
    if len(L)<2: continue
    cs=defaultdict(list)
    for g in L: cs[spec(nx.to_numpy_array(nx.complement(g)))].append(g)
    if len(cs)>1:
        integral=all(abs(x-round(x))<1e-6 for x in k[0]) and all(abs(x-round(x))<1e-6 for x,_ in k[1])
        best.append((integral,k,[ (s,[sorted(g.edges()) for g in gs][0]) for s,gs in cs.items()]))
print(n,'classes',len(best),'integral',sum(b[0] for b in best))
for b in best:
    if b[0]: print(b[1]); [print('   ',x) for x in b[2]]
