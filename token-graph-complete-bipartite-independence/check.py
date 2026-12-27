import itertools, networkx as nx
from math import comb
def check(m,n,k):
    V=list(itertools.combinations(range(m+n),k)); idx={v:i for i,v in enumerate(V)}
    G=nx.Graph(); G.add_nodes_from(range(len(V)))
    for v in V:
        s=set(v)
        for x in s:
            for y in set(range(m+n))-s:
                if (x<m)!=(y<m):
                    w=tuple(sorted(s-{x}|{y})); G.add_edge(idx[v],idx[w])
    M=nx.bipartite.maximum_matching(G,top_nodes=[idx[v] for v in V if sum(1 for a in v if a<m)%2==0])
    alpha=len(V)-len(M)//2
    E=sum(comb(m,i)*comb(n,k-i) for i in range(0,k+1,2)); O=comb(m+n,k)-E
    return alpha,max(E,O)
bad=0
for m in range(1,7):
  for n in range(m,8):
    for k in range(1,m+n):
      if comb(m+n,k)>4000: continue
      a,b=check(m,n,k)
      if a!=b: print("FAIL",m,n,k,a,b); bad+=1
print("done bad",bad)
