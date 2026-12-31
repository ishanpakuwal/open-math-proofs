import random, networkx as nx, sys
from pre import pre
rng=random.Random(5)
mp=0
for it in range(int(sys.argv[1])):
    n=rng.randint(5,40)
    # random tree with varied shapes
    if rng.random()<0.5:
        T=nx.random_labeled_tree(n,seed=rng.randint(0,10**9))
    else:
        T=nx.Graph(); T.add_node(0)
        for v in range(1,n): T.add_edge(v, rng.randint(max(0,v-rng.choice([1,2,3,v])),v-1))
    adj={v:list(T[v]) for v in T}
    s=list(range(n)); rng.shuffle(s)
    p,c=pre(adj,n,s)
    if c!=2 or p>mp:
        mp=max(mp,p); print(n,p,c); sys.stdout.flush()
print('done',mp)
