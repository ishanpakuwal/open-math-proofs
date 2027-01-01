import sympy as sp, itertools, networkx as nx
p=13; Q={(x*x)%p for x in range(1,p)}
E=[(i,j) for i in range(p) for j in range(i+1,p) if (j-i)%p in Q]
w=[3, 4, 3, -2, 2, -2, 4, -3, -2, 2, 2, 2, 3, -4, -2, 2, -3, -3, -2, 2, -2, -2, -2, 1, 2, -2, -1, 3, -4, 2, -3, -2, 3, 3, 3, -2, -4, -4, -3]
W=sp.zeros(p,p)
for (i,j),x in zip(E,w): W[i,j]=W[j,i]=x
x=sp.symbols('x'); cp=sp.Poly(W.charpoly(x).as_expr(),x); c=cp.all_coeffs()
print(c)
nz=[a for a in c if a!=0]; ch=sum(1 for a,b in zip(nz,nz[1:]) if a*b<0)
print('sign changes (=#positive roots, real-rooted)',ch,' zero root mult', len(c)-1-max(i for i,a in enumerate(c) if a!=0) )
# negative roots: sign changes of p(-x)
c2=sp.Poly(cp.as_expr().subs(x,-x),x).all_coeffs(); nz=[a for a in c2 if a!=0]
print('negative roots',sum(1 for a,b in zip(nz,nz[1:]) if a*b<0))
G=nx.Graph(E); print('alpha',max(len(q) for q in nx.find_cliques(nx.complement(G))))
