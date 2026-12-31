import sys, random, networkx as nx
def lexplus(adj,n,sigma):
    pos={v:i for i,v in enumerate(sigma)}
    lab={v:[] for v in range(n)}; rem=set(range(n)); out=[]
    for step in range(n):
        best=max(rem,key=lambda v:(lab[v],pos[v]))
        out.append(best); rem.remove(best)
        for w in adj[best]:
            if w in rem: lab[w].append(n-step)
    return tuple(out)
def cycle_from(adj,n,s):
    seen={}; x=tuple(s); i=0
    while x not in seen:
        seen[x]=i; x=lexplus(adj,n,x); i+=1
    return i-seen[x]
def run(G,tries,rng):
    n=G.number_of_nodes(); adj={v:list(G[v]) for v in G}
    best=0
    for _ in range(tries):
        s=list(range(n)); rng.shuffle(s)
        c=cycle_from(adj,n,s); best=max(best,c)
        if c>2: return c,s
    return best,None
if __name__=='__main__':
    rng=random.Random(1)
    mode=sys.argv[1]
    if mode=='tree':
        for n in range(3,int(sys.argv[2])+1):
            cnt=0;mx=0
            for T in nx.nonisomorphic_trees(n):
                T=nx.convert_node_labels_to_integers(T)
                c,s=run(T,int(sys.argv[3]),rng); cnt+=1; mx=max(mx,c)
                if c>2: print('FOUND',n,c,list(T.edges()),s); sys.stdout.flush()
            print(n,cnt,'max',mx); sys.stdout.flush()
