import networkx as nx, random, subprocess, sys
n=int(sys.argv[1]); iters=int(sys.argv[2]); random.seed(int(sys.argv[3]))
P=subprocess.Popen(['./cnt'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def cnt(G):
    E=list(G.edges()); P.stdin.write(f"{n} {len(E)} "+' '.join(f'{u} {v}' for u,v in E)+"\n"); P.stdin.flush()
    return int(P.stdout.readline())
def minimize(G):
    es=list(G.edges()); random.shuffle(es)
    for e in es:
        G.remove_edge(*e)
        if nx.node_connectivity(G)<3: G.add_edge(*e)
    return G
W=(n-1)*(n-2)*(n-3)//6
best=None
for t in range(iters):
    G=nx.random_regular_graph(3 if n%2==0 else 4, n) if random.random()<0.5 else nx.gnm_random_graph(n, random.randint(2*n,3*n))
    if nx.node_connectivity(G)<3: continue
    G=minimize(G); c=cnt(G)
    # local improvement: add random edge then re-minimize
    for s in range(30):
        H=G.copy(); u,v=random.sample(range(n),2)
        if H.has_edge(u,v): continue
        H.add_edge(u,v); H=minimize(H); c2=cnt(H)
        if c2<=c: G,c=H,c2
    if best is None or c<best[0]:
        best=(c,nx.to_graph6_bytes(G,header=False).decode().strip(),sorted(d for _,d in G.degree())); print(best,'wheel',W,flush=True)
