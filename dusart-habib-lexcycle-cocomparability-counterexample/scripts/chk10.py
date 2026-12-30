import sys, networkx as nx
exec(open('cyc.py').read().split('E=[')[0])
g=sys.argv[1].encode(); G=nx.from_graph6_bytes(g); n=G.number_of_nodes()
def umb(order):
    pos={v:i for i,v in enumerate(order)}
    for a,c in G.edges():
        i,j=sorted((pos[a],pos[c]))
        for b in order[i+1:j]:
            if not G.has_edge(order[i],b) and not G.has_edge(b,order[j]): return False
    return True
adj={v:set(G[v]) for v in G}
L=lexbfs_all(adj,n); f={s:lexplus(adj,n,s) for s in L}
seen=set()
for s in L:
    path=[];x=s;idx={}
    while x not in idx and x not in seen:
        idx[x]=len(path);path.append(x);x=f[x]
    if x in idx:
        cyc=path[idx[x]:]
        print(len(cyc),[umb(c) for c in cyc], [list(c) for c in cyc] if len(cyc)>2 else '')
    seen.update(path)
print(sorted(G.edges()))
