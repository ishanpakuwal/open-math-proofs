import sys, itertools, networkx as nx
n=int(sys.argv[1]); seen=set()
# 2-uniform words up to relabel: canonical (first occurrences in order 0,1,2..)
def dfs(w,cnt,nxt):
    if len(w)==2*n:
        E=[(x,y) for x in range(n) for y in range(x+1,n) if (lambda s: all(s[i]!=s[i+1] for i in range(len(s)-1)))([c for c in w if c in (x,y)])]
        G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(E)
        seen.add(nx.to_graph6_bytes(G,header=False).decode().strip()); return
    for z in range(min(nxt+1,n)):
        if cnt[z]<2:
            cnt[z]+=1;w.append(z);dfs(w,cnt,max(nxt,z+1));w.pop();cnt[z]-=1
dfs([],[0]*n,0)
open(f'circ{n}.g6','w').write('\n'.join(seen)+'\n')
