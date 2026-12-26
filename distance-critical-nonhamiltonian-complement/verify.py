import networkx as nx, itertools
def build():
    G=nx.Graph()
    L=['b0','b1','b2']; R=['b3','b4','b5']
    A=[]
    for x in L:
        for y in R:
            a='a_'+x+y; A.append(a); G.add_edge(a,x); G.add_edge(a,y)
    for a1,a2 in itertools.combinations(A,2): G.add_edge(a1,a2)
    for x in L: G.add_edge('c1',x)
    for y in R: G.add_edge('c2',y)
    G.add_edge('c1','c2')
    return G,A
def distance_critical(G):
    D=dict(nx.all_pairs_shortest_path_length(G)); V=list(G)
    bad=[]
    for v in V:
        H=G.copy(); H.remove_node(v); DH=dict(nx.all_pairs_shortest_path_length(H))
        ok=False
        for u,w in itertools.combinations([x for x in V if x!=v],2):
            if DH[u].get(w,10**9)!=D[u][w]: ok=True;break
        if not ok: bad.append(v)
    return bad
def has_ham_cycle(H):
    # simple DP over subsets (n=17 -> 2^17*17 states)
    V=list(H); n=len(V); idx={v:i for i,v in enumerate(V)}
    adj=[0]*n
    for u,w in H.edges(): adj[idx[u]]|=1<<idx[w]; adj[idx[w]]|=1<<idx[u]
    dp=[0]*(1<<n); dp[1]=1
    for S in range(1<<n):
        if not (S&1) or not dp[S]: continue
        m=dp[S]; j=0
        while m:
            if m&1:
                nb=adj[j]&~S
                while nb:
                    b=nb&-nb; k=b.bit_length()-1; dp[S|b]|=1<<k; nb^=b
            m>>=1; j+=1
    full=(1<<n)-1; m=dp[full]
    return any((m>>j)&1 and (adj[j]&1) for j in range(n))
G,A=build()
print('n',G.number_of_nodes(),'connected',nx.is_connected(G),'diameter',nx.diameter(G),'clique',len(A))
print('non-critical vertices:',distance_critical(G))
H=nx.complement(G)
print('complement Hamiltonian:',has_ham_cycle(H))
