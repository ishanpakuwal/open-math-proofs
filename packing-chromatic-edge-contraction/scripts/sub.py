import networkx as nx, sys
from pk import chirho
from chain import rho
def Hgraph(P,n):
    G=nx.Graph()
    def clique(C):
        for a in C:
            for b in C:
                if a<b: G.add_edge(a,b)
    clique([('p',0,t) for t in range(n)]+[('x',)])
    for j in range(1,P+1):
        C=[('p',j,t) for t in range(n)]
        if j>=2: C.append(('s',j))
        if j<P: C.append(('s',j+1))
        if j==1: C.append(('y',))
        clique(C)
    G.add_edge(('x',),('y',)); return G
def Ggraph(P,n):
    H=Hgraph(P,n); H.remove_edge(('x',),('y',)); H.add_edge(('x',),('m',)); H.add_edge(('m',),('y',)); return H
if __name__=="__main__":
    P,n=map(int,sys.argv[1:3])
    H=Hgraph(P,n); G=Ggraph(P,n)
    D=nx.diameter(G)
    rG=[rho(G,i) for i in range(1,D+1)]; rH=[rho(H,i) for i in range(1,D+1)]
    print("rhoG",rG); print("rhoH",rH)
    print("lowerH",len(H)-sum(r-1 for r in rH),"crude lowerG",len(G)-sum(r-1 for r in rG))
    if len(sys.argv)>3: print("G",chirho(G,tl=200),"H",chirho(H,tl=200),flush=True)
