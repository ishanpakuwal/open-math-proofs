import sys, random, networkx as nx
exec(open('cyc.py').read().split('E=[')[0])
def lexplus_pr(adj,n,sig):
    classes=[list(reversed(sig))]; out=[]
    while classes:
        v=classes[0].pop(0)
        if not classes[0]: classes.pop(0)
        out.append(v); new=[]
        for C in classes:
            A=[u for u in C if u in adj[v]]; B=[u for u in C if u not in adj[v]]
            if A: new.append(A)
            if B: new.append(B)
        classes=new
    return tuple(out)
random.seed(1); bad=0
for t in range(3000):
    n=random.randint(3,10); G=nx.gnp_random_graph(n,random.random())
    adj={v:set(G[v]) for v in G}; s=list(range(n)); random.shuffle(s)
    if lexplus(adj,n,tuple(s))!=lexplus_pr(adj,n,tuple(s)): bad+=1
print('mismatch',bad)
G=nx.from_graph6_bytes(b'I?opvRm{w'); adj={v:set(G[v]) for v in G}
s=(0, 4, 7, 8, 9, 1, 6, 2, 5, 3)
for i in range(5): print(s); s=lexplus_pr(adj,10,s)
