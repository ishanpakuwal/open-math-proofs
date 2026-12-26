import numpy as np, networkx as nx, random, math
random.seed(5)
def check(G):
    n=G.number_of_nodes()
    A=nx.to_numpy_array(G,nodelist=range(n)); L=np.diag(A.sum(1))-A
    w,V=np.linalg.eigh(L); lam=w[1]
    d=dict(nx.all_pairs_shortest_path_length(G))
    D={v for v in range(n) if max(d[v].values())>=3}
    k=len(D)/2; m=n-2*k
    f=((n-k+1)-math.sqrt((n-k+1)**2-4*m))/2
    assert lam>=f-1e-9,(lam,f)
    if lam>1-1e-7: return 0
    x=V[:,1]
    M,u,v=max((x[a]-x[b],a,b) for a in range(n) for b in range(n) if a!=b and not A[a,b])
    x=x/M; X,Y=x[u],-x[v]
    S=[c for c in range(n) if A[u,c]]; T=[c for c in range(n) if A[v,c]]
    assert not set(S)&set(T) and u in D and v in D
    if X<Y: x=-x;u,v=v,u;S,T=T,S;X,Y=Y,X
    al={c:X-x[c] for c in S}; be={c:x[c]+Y for c in T}
    e=1e-8
    assert min(al.values())>-e and min(be.values())>-e and Y>-e
    assert abs(sum(al.values())-lam*X)<e and abs(sum(be.values())-lam*Y)<e
    De=X-Y; s=lam*De/(2-lam); base=(1-lam)*(1+s*De); dv=-lam*(1+s*De)/2
    tot=0
    for w in range(n):
        F=0 if w in S else sum(x[c]-x[w] for c in S if A[w,c])
        g=0 if w in T else sum(x[w]-x[c] for c in T if A[w,c])
        H=(1+s)*F+(1-s)*g+2*s*x[w]; tot+=H
        lo=base if w not in D else dv
        if w in S: lo+=(1+s)*(lam*X-al[w])
        if w in T: lo+=(1-s)*(lam*Y-be[w])
        assert H>=lo-e,(H,lo,w in D,w in S,w in T)
    assert abs(tot-(lam*(1+s)*X*(len(S)-lam)+lam*(1-s)*Y*(len(T)-lam)))<1e-7
    return 1
cnt=0
for G in nx.graph_atlas_g():
    if G.number_of_nodes()>1 and nx.is_connected(G): cnt+=check(nx.convert_node_labels_to_integers(G))
print('atlas',cnt)
for t in range(40000):
    n=random.randint(6,16); r=random.random()
    G=nx.gnp_random_graph(n,random.uniform(.1,.6),seed=t)
    if r<.5: # two hubs structure
        G=nx.gnp_random_graph(n,random.uniform(0,.5),seed=t); a=random.randint(2,n-1)
        G.remove_edges_from([(i,j) for i in range(a) for j in range(a,n) if G.has_edge(i,j) and random.random()<.85])
        G.add_edges_from((0,i) for i in range(1,a)); G.add_edges_from((a,i) for i in range(a+1,n)); G.add_edge(0,a)
    if nx.is_connected(G): cnt+=check(G)
print(cnt)
