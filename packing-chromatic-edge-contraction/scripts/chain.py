import networkx as nx, sys
from pk import chirho, contract
from ortools.sat.python import cp_model
def chain(P,n):
    G=nx.Graph(); 
    for j in range(P+1):
        C=[('p',j,t) for t in range(n)]
        if j>=1: C.append(('s',j))
        if j<P: C.append(('s',j+1))
        for a in C:
            for b in C:
                if a<b: G.add_edge(a,b)
    return G
def rho(G,i):
    d=dict(nx.all_pairs_shortest_path_length(G)); V=list(G)
    m=cp_model.CpModel(); x={v:m.NewBoolVar("") for v in V}
    for a in range(len(V)):
        for b in range(a+1,len(V)):
            if d[V[a]][V[b]]<=i: m.AddBoolOr([x[V[a]].Not(),x[V[b]].Not()])
    m.Maximize(sum(x.values())); s=cp_model.CpSolver(); s.parameters.num_workers=8; s.Solve(m); return int(s.ObjectiveValue())
def bound(P,n,k):
    G=chain(P,n); H=contract(G,(('s',k),('s',k+1)))
    D=nx.diameter(G)
    bG=[P//i+1 for i in range(1,D+1)]
    rH=[rho(H,i) for i in range(1,D+1)]
    up=len(G)-sum(b-1 for b in bG); lo=len(H)-sum(r-1 for r in rH)
    return up,lo,bG,rH
if __name__=="__main__":
    P,n,k=map(int,sys.argv[1:4])
    up,lo,bG,rH=bound(P,n,k); print("upperG",up,"lowerH",lo,"diff>=",lo-up,bG,rH,flush=True)
    if len(sys.argv)>4:
        G=chain(P,n); H=contract(G,(('s',k),('s',k+1)))
        print(chirho(G,tl=100),chirho(H,tl=100))
