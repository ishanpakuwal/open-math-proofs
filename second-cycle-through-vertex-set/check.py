"""Checks (1) the parity theorem and (2) Conjecture 2.1 of arXiv 1402.5783 on random graphs, by listing all cycles."""
import random,sys
def cycles(adj,G,a,b):
    # all cycles through edge ab that contain every vertex of G; each once, as edge sets
    out=[]
    n=len(adj)
    def rec(x,vis,p):
        if x==a:
            return
        for y in adj[x]:
            if y==a and len(p)>=3 and all(g in vis for g in G): out.append(tuple(p))
            elif y not in vis:
                rec(y,vis|{y},p+[y])
    rec(b,frozenset((a,b)),[a,b]); return out
random.seed(1); t1=t2=0; many=0
for it in range(6000):
    k=random.randint(3,6); m=random.randint(0,4); n=k+m
    H=[(i,(i+1)%k) for i in range(k)]; Hs={frozenset(e) for e in H}
    # random spanning connected graph avoiding H
    F=[]; free=[(i,j) for i in range(n) for j in range(i) if frozenset((i,j)) not in Hs]; random.shuffle(free)
    par=list(range(n))
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    for i,j in free:
        if f(i)!=f(j): par[f(i)]=f(j); F.append((i,j))
        elif random.random()<.1: F.append((i,j))
    if len({f(i) for i in range(n)})>1: continue
    adj=[set() for _ in range(n)]
    for i,j in H+F: adj[i].add(j);adj[j].add(i)
    c=sum(1 for i in range(k) for _ in cycles(adj,range(k),i,(i+1)%k))
    assert c>k; t2+=1        # H alone gives exactly k; more means a second cycle
    # parity: random graph with right degrees outside ends of the edge ab
    es=[(i,j) for i in range(n) for j in range(i) if random.random()<.5]
    a,b=random.sample(range(n),2)
    adj=[set() for _ in range(n)]
    for i,j in es+[(a,b)]: adj[i].add(j);adj[j].add(i)
    # Gamma := odd-degree vertices (plus maybe a,b): the theorem's degree condition holds by construction
    G=[v for v in range(n) if v not in(a,b) and len(adj[v])%2]
    if not G: continue   # the theorem needs a vertex of Gamma other than a, b
    c=len(cycles(adj,G,a,b)); assert c%2==0; t1+=1; many+=c>0
print("parity theorem ok on",t1,"graphs,",many,"with at least one cycle; conjecture ok on",t2,"graphs")
