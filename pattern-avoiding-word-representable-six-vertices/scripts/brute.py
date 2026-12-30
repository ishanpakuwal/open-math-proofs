import sys, itertools, networkx as nx
n=int(sys.argv[1]); pat=tuple(int(c)-1 for c in sys.argv[2])
def avoids(w):
    for c in itertools.combinations(w,3):
        if len(set(c))==3 and tuple(sorted(range(3),key=lambda i:c[i]))==tuple(sorted(range(3),key=lambda i:pat[i])): return False
    return True
res=set()
for mult in itertools.product([1,2],repeat=n):
    base=[i for i in range(n) for _ in range(mult[i])]
    for w in set(itertools.permutations(base)):
        if not avoids(w): continue
        G=nx.Graph();G.add_nodes_from(range(n))
        for x in range(n):
            for y in range(x+1,n):
                s=[c for c in w if c in (x,y)]
                if all(s[i]!=s[i+1] for i in range(len(s)-1)): G.add_edge(x,y)
        res.add(nx.to_graph6_bytes(G,header=False).decode().strip())
open(f'b{n}_{sys.argv[2]}.g6','w').write('\n'.join(res)+'\n')
