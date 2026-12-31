E=[(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 9), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 7), (2, 9), (2, 10), (3, 4), (3, 5), (3, 8), (3, 10), (3, 11), (4, 5), (4, 6), (4, 8), (5, 10), (5, 11)]
n=12; A=[[False]*n for _ in range(n)]
for a,b in E: A[a][b]=A[b][a]=True
# umbrella-free ordering: a<b<c, ac edge => ab or bc edge. backtrack building prefix; check new vertex c as last
import sys
sys.setrecursionlimit(10000)
def ok(pre,c):
    for i,a in enumerate(pre):
        if A[a][c]:
            for b in pre[i+1:]:
                if not A[a][b] and not A[b][c]: return False
    return True
# but adding later vertices can't fix; umbrella with c last is checked when c added; umbrellas only involve prefix → complete check
found=None
def bt(pre,rem):
    global found
    if found: return
    if not rem: found=list(pre); return
    for c in list(rem):
        if ok(pre,c):
            pre.append(c); rem.remove(c); bt(pre,rem); rem.add(c); pre.pop()
            if found: return
bt([],set(range(n)))
print('cocomparability ordering:',found)
# asteroidal triple?
import itertools,networkx as nx
G=nx.Graph(E)
def at(G):
    for x,y,z in itertools.combinations(G,3):
        good=True
        for (u,v,w) in [(x,y,z),(y,z,x),(z,x,y)]:
            H=G.copy(); H.remove_nodes_from([t for t in G[w]]+[w])
            if u not in H or v not in H or not nx.has_path(H,u,v): good=False;break
        if good: return (x,y,z)
print('asteroidal triple:',at(G))
