import itertools, networkx as nx
from lc import lexplus
for n in range(2,9):
    mx=0
    for T in nx.nonisomorphic_trees(n):
        adj={v:list(T[v]) for v in T}
        for s in itertools.permutations(range(n)):
            x=s; seq=[]
            for i in range(6): x=lexplus(adj,n,x); seq.append(x)
            # seq[i]=sigma_{i+1}
            assert seq[2]==seq[4] and seq[3]==seq[5], (n,list(T.edges()),s)
            if seq[1]!=seq[3]: mx=3
            elif seq[0]!=seq[2]: mx=max(mx,2)
    print(n,'ok, max preperiod',mx)
