import sys, itertools, subprocess
n=int(sys.argv[1]); pat=sys.argv[2]  # '132' or '123'
graphs=set()
def alt(w,x,y):
    s=[c for c in w if c==x or c==y]
    return all(s[i]!=s[i+1] for i in range(len(s)-1))
def g6(w):
    E=[(x,y) for x in range(n) for y in range(x+1,n) if alt(w,x,y)]
    return E
out=open(f'words{n}_{pat}.txt','w')
cnt=0
# DFS; state: word, counts, forbidden mask (132: values z s.t. exists a<z<b with a before b)
# 123: forbidden z s.t. exists a<b<z, a before b  -> forbid z > min b that has smaller before; track minimal 'b'
def dfs(w,cnt_,forb,minb,mn):
    global cnt
    if w and all(c>=1 for c in cnt_):
        E=g6(w); key=tuple(E)
        if key not in graphs:
            graphs.add(key); out.write(' '.join(map(str,w))+'\n')
    for z in range(n):
        if cnt_[z]>=2: continue
        if pat=='132':
            if forb>>z &1: continue
            nf=forb
            for a in set(w):
                if a<z:
                    for t in range(a+1,z): nf|=1<<t
            cnt_[z]+=1; w.append(z); dfs(w,cnt_,nf,minb,mn); w.pop(); cnt_[z]-=1
        else:
            if z>minb: continue
            nm=minb
            if mn<z: nm=min(minb,z)
            cnt_[z]+=1; w.append(z); dfs(w,cnt_,forb,nm,min(mn,z)); w.pop(); cnt_[z]-=1
dfs([], [0]*n, 0, 10**9, 10**9)
out.close()
# write graph6 for edge lists
import networkx as nx
with open(f'g{n}_{pat}.g6','w') as f:
    for E in graphs:
        G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
        f.write(nx.to_graph6_bytes(G,header=False).decode())
print(len(graphs))
