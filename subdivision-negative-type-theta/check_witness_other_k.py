import networkx as nx, random, itertools, sys
from subdivision_gap import subdiv
from check_witness import min_theta
def checkk(G,k):
    H=subdiv(G,k)
    branch=[x for x in H if x[0]=='o' and H.degree(x)>=3]
    mt=min_theta(H,branch)
    if mt is None: return None
    cost,u,v,paths=mt
    paths.sort(key=len); P1,P2,P3=paths
    L1,L2,L3=len(P1)-1,len(P2)-1,len(P3)-1
    d=dict(nx.all_pairs_shortest_path_length(H))
    best=None
    for c2 in {(L1+L2)//2,(L1+L2+1)//2}:
      for c3 in {(L1+L3)//2,(L1+L3+1)//2}:
        xs=[P1[s] for s in (0,1,2)]; ys=[P2[c2-s] for s in (0,1,2)]; zs=[P3[c3-s] for s in (0,1,2)]
        for i in (0,1):
            B=[xs[i],ys[i],zs[i]]; R=[xs[i+1],ys[i+1],zs[i+1]]
            val=sum(d[a][b] for a,b in itertools.combinations(B,2))+sum(d[a][b] for a,b in itertools.combinations(R,2))-sum(d[a][b] for a in B for b in R)
            best=val if best is None else max(best,val)
    return best,(L1,L2,L3)
random.seed(3)
for k in (3,4,5,6):
    worst=None
    for t in range(80):
        n=random.randint(4,8); G=nx.gnp_random_graph(n,random.uniform(0.3,0.9))
        if not nx.is_connected(G): continue
        r=checkk(G,k)
        if r is None: continue
        worst=r if worst is None or r[0]<worst[0] else worst
    print(k,worst)
