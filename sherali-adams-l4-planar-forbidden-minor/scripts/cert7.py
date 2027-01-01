import itertools, numpy as np, networkx as nx, json
from fractions import Fraction as F
from sa import build
y=np.load('y7.npy'); n=7; subs,idx,A=build(n,4)
yr={T:F(round(y[i]*20),20) for i,T in enumerate(subs)}
assert max(abs(float(yr[T])-y[i]) for i,T in enumerate(subs))<1e-6
# exact check: each 4-subset distribution nonneg
def p(S,x):
    ones=[S[i] for i in range(4) if x[i]]; zeros=[S[i] for i in range(4) if not x[i]]
    s=F(0)
    for k in range(len(zeros)+1):
        for U in itertools.combinations(zeros,k):
            s+=(-1)**k*yr[tuple(sorted(ones+list(U)))]
    return s
mn=min(p(S,x) for S in itertools.combinations(range(n),4) for x in itertools.product([0,1],repeat=4))
print('min prob',mn, 'y_empty',yr[()])
G=nx.from_graph6_bytes(b'FUz^o'); E=sorted(tuple(sorted(e)) for e in G.edges())
a=[F(x) for x in "2 1/2 -1 0 -1/2 0 -1/2 -1 -1/2 -1/2 -1/2 -1/2 -1/2 1/2 -1/2 1/2 1 1 1/2 -1/2 -1/2 1/2".split()]
a=[2*x for x in a]  # integer objective
val=sum(a[i]*yr[(i,)] for i in range(n))+sum(a[n+k]*yr[e] for k,e in enumerate(E))
best=min(sum(a[i]*x[i] for i in range(n))+sum(a[n+k]*x[i]*x[j] for k,(i,j) in enumerate(E)) for x in itertools.product([0,1],repeat=n))
print('objective (minimise) a =',[int(v) for v in a]); print('LP point value',val,'integer min',best)
json.dump({'graph6':'FUz^o','edges':E,'a_nodes':[int(v) for v in a[:n]],'a_edges':[int(v) for v in a[n:]],'y':{','.join(map(str,T)):str(v) for T,v in yr.items()}},open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'cert7.json','w'),indent=0)
