import itertools,sys
import networkx as nx
def dags(n):
    pairs=list(itertools.combinations(range(n),2))
    for skel_bits in range(1<<len(pairs)):
        E=[pairs[i] for i in range(len(pairs)) if skel_bits>>i&1]
        for ori in range(1<<len(E)):
            D=[(a,b) if not(ori>>i&1) else (b,a) for i,(a,b) in enumerate(E)]
            g=nx.DiGraph(); g.add_nodes_from(range(n)); g.add_edges_from(D)
            if nx.is_directed_acyclic_graph(g): yield skel_bits,g
def vs(g):
    s=set()
    for c in g:
        ps=sorted(g.predecessors(c))
        for a,b in itertools.combinations(ps,2):
            if not g.has_edge(a,b) and not g.has_edge(b,a): s.add((a,b,c))
    return frozenset(s)
n=int(sys.argv[1])
cls={}
for sk,g in dags(n): cls.setdefault((sk,vs(g)),[]).append(g)
bad=0;tot=0;badsimple=0
for key,L in cls.items():
    for G in L:
        for H in L:
            if G is H: continue
            tot+=1
            trip=[]
            for (w,u) in G.edges():
                if H.has_edge(u,w):
                    P=set(G.predecessors(u))-{w}
                    if P==set(H.predecessors(w))-{u}: trip.append((w,u,P))
            assert trip
            de=lambda g,x: nx.descendants(g,x)
            def single(w,u,P):
                okG = set(G.predecessors(w))<=P and not (P & de(G,w))
                okH = set(H.predecessors(u))<=P and not (P & de(H,u))
                return okG or okH
            if not any(single(*t) for t in trip): bad+=1
            if not all(single(*t) for t in trip): badsimple+=1
print(n,'pairs',tot,'no good triple',bad,'some triple bad',badsimple)
if n==3:
  for key,L in cls.items():
    for G in L:
      for H in L:
        if G is H: continue
        trip=[(w,u,set(G.predecessors(u))-{w}) for (w,u) in G.edges() if H.has_edge(u,w) and set(G.predecessors(u))-{w}==set(H.predecessors(w))-{u}]
        print(sorted(G.edges()),sorted(H.edges()),trip)
