import networkx as nx, numpy as np, pickle, itertools, time
from networkx.algorithms import isomorphism
from opt import run
S=10000
def parr(T):
    c=max(T.nodes,key=T.degree)
    order=[c]+[v for u,v in nx.bfs_edges(T,c)]
    idx={v:i for i,v in enumerate(order)}
    par=[0]*len(order)
    for u,v in nx.bfs_edges(T,c): par[idx[v]]=idx[u]
    return par
def graph(par):
    G=nx.Graph(); G.add_nodes_from(range(len(par)))
    G.add_edges_from((i,par[i]) for i in range(1,len(par))); return G
def place(par):
    T=graph(par); n=len(par)
    if n==1: return [(0,0,0)]
    if n==2: return [(0,0,0),(S,0,0)]
    for m2 in (1.21,1.12,1.08):
        sol=run(T,m2=m2,tries=100)
        if sol is None: continue
        order,pp,idx,U=sol
        pos={order[0]:np.zeros(3)}
        for v in order[1:]: pos[v]=pos[pp[v]]+U[idx[v]]
        P=[tuple(int(round(S*x)) for x in pos[i]) for i in range(n)]
        if check(par,P): return P
    raise Exception(par)
def adj(par,i,j): return (i>0 and par[i]==j) or (j>0 and par[j]==i)
def check(par,P):
    n=len(par)
    for i,j in itertools.combinations(range(n),2):
        d=sum((a-b)**2 for a,b in zip(P[i],P[j]))
        if adj(par,i,j):
            if not ((S-3)**2<=d<=(S+3)**2): return False
        elif d<(S*103//100)**2: return False
    return True
t0=time.time()
cat=[]  # list of (par,P)
bysize={}
for n in range(1,14):
    Ts=[nx.empty_graph(1)] if n==1 else list(nx.nonisomorphic_trees(n))
    for T in Ts:
        par=parr(T); cat.append([par,place(par)]); bysize.setdefault(n,[]).append(len(cat)-1)
    print(n,len(Ts),round(time.time()-t0,1),flush=True)
G=[graph(p) for p,_ in cat]
hashes={}
for k,g in enumerate(G): hashes.setdefault((g.number_of_nodes(),nx.weisfeiler_lehman_graph_hash(g)),[]).append(k)
certs=[]
for k,(par,P) in enumerate(cat):
    s=len(par); row=[]
    if s<13:
        for l in range(s):
            p2=par+[l]; g2=graph(p2)
            for t in hashes[(s+1,nx.weisfeiler_lehman_graph_hash(g2))]:
                gm=isomorphism.GraphMatcher(g2,G[t])
                if gm.is_isomorphic():
                    pi=[gm.mapping[i] for i in range(s+1)]
                    sg=[0]*(s+1)
                    for i,v in enumerate(pi): sg[v]=i
                    row.append((t,pi,sg)); break
            else: raise Exception
    certs.append(row)
print('certs',sum(len(r) for r in certs),round(time.time()-t0,1))
pickle.dump((cat,certs),open('catalogue.pkl','wb'))
