import random, networkx as nx, sys
from lc import lexplus
rng=random.Random(3)
def pre(adj,n,s):
    seq=[tuple(s)]; idx={tuple(s):0}
    while True:
        x=lexplus(adj,n,seq[-1])
        if x in idx: return idx[x], len(seq)-idx[x]
        idx[x]=len(seq); seq.append(x)
if __name__=="__main__":
  for n in range(3,int(sys.argv[1])+1):
     mp=0;mc=0
     for T in nx.nonisomorphic_trees(n):
         adj={v:list(T[v]) for v in T}
         for _ in range(int(sys.argv[2])):
             s=list(range(n)); rng.shuffle(s)
             p,c=pre(adj,n,s); 
             if p>mp: mp=p; ex=(list(T.edges()),s)
             mc=max(mc,c)
     print(n,'max preperiod',mp,'max cycle',mc); sys.stdout.flush()
