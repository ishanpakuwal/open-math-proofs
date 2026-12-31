import itertools, networkx as nx
from lc import lexplus
for T in nx.nonisomorphic_trees(6):
    adj={v:list(T[v]) for v in T}
    for s in itertools.permutations(range(6)):
        seq=[s]
        for i in range(5): seq.append(lexplus(adj,6,seq[-1]))
        if seq[2]!=seq[4]:
            print(sorted(T.edges()),[''.join(map(str,x)) for x in seq]); raise SystemExit
