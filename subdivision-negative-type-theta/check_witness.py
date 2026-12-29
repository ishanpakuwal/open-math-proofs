import networkx as nx, random, itertools, sys
from subdivision_gap import subdiv
def min_theta(H, branch):
    best=None
    for u,v in itertools.combinations(branch,2):
        # split vertices
        D=nx.DiGraph()
        for x in H:
            cap = 3 if x in (u,v) else 1
            D.add_edge((x,'i'),(x,'o'),capacity=cap,weight=0)
        for a,b in H.edges():
            D.add_edge((a,'o'),(b,'i'),capacity=1,weight=1); D.add_edge((b,'o'),(a,'i'),capacity=1,weight=1)
        D.add_node('S'); D.add_edge('S',(u,'i'),capacity=3,weight=0)
        fv=nx.maximum_flow_value(D,'S',(v,'o'))
        if fv<3: continue
        F=nx.max_flow_min_cost(D,'S',(v,'o'))
        cost=nx.cost_of_flow(D,F)
        if best is None or cost<best[0]:
            # extract 3 paths
            paths=[]
            used={(a,b) for a in F for b in F[a] if F[a][b]>0}
            for _ in range(3):
                p=[u]; cur=u
                while cur!=v:
                    nxt=[b[0] for (a,b) in list(used) if a==(cur,'o') and b[1]=='i']
                    w=nxt[0]; used.discard(((cur,'o'),(w,'i'))); p.append(w); cur=w
                paths.append(p)
            best=(cost,u,v,paths)
    return best
def check(G):
    H=subdiv(G,3)
    branch=[x for x in H if x[0]=='o']
    mt=min_theta(H,branch)
    if mt is None: return None
    cost,u,v,paths=mt
    paths.sort(key=len)
    P1,P2,P3=paths
    L1,L2,L3=len(P1)-1,len(P2)-1,len(P3)-1
    d=dict(nx.all_pairs_shortest_path_length(H))
    c2=(L1+L2)//2; c3=(L1+L3)//2
    xs=[P1[s] for s in (0,1,2)]; ys=[P2[c2-s] for s in (0,1,2)]; zs=[P3[c3-s] for s in (0,1,2)]
    best=None
    for i in (0,1):
        B=[xs[i],ys[i],zs[i]]; R=[xs[i+1],ys[i+1],zs[i+1]]
        val=sum(d[a][b] for a,b in itertools.combinations(B,2))+sum(d[a][b] for a,b in itertools.combinations(R,2))-sum(d[a][b] for a in B for b in R)
        best=val if best is None else max(best,val)
    return best,(L1,L2,L3)
if __name__=="__main__":
 random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
 bad=0
 for t in range(300):
     n=random.randint(4,9); p=random.uniform(0.3,0.9)
     G=nx.gnp_random_graph(n,p)
     if not nx.is_connected(G): continue
     r=check(G)
     if r is None: continue
     if r[0]<1: bad+=1; print('BAD',r,nx.to_graph6_bytes(G))
 print('bad',bad)
 for G,name in [(nx.complete_graph(4),'K4'),(nx.complete_graph(7),'K7'),(nx.complete_bipartite_graph(2,3),'K23'),(nx.petersen_graph(),'P')]:
     print(name,check(G))
 