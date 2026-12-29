import networkx as nx, random
from check_witness import check
random.seed(5); bad=0; cnt=0
for t in range(400):
    kind=random.choice(['reg','sparse','tree+'])
    if kind=='reg':
        n=random.choice([6,8,10]); G=nx.random_regular_graph(3,n)
    elif kind=='sparse':
        n=random.randint(5,12); G=nx.gnm_random_graph(n,n+random.randint(1,3))
    else:
        n=random.randint(5,12); G=nx.random_labeled_tree(n) if hasattr(nx,'random_labeled_tree') else nx.random_tree(n)
        for _ in range(random.randint(2,3)):
            a,b=random.sample(list(G),2); G.add_edge(a,b)
    if not nx.is_connected(G): continue
    r=check(G)
    if r is None: continue
    cnt+=1
    if r[0]<1: bad+=1; print('BAD',r)
print('tested',cnt,'bad',bad)
