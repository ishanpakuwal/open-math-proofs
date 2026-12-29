import sympy as sp, networkx as nx
E=[(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (5, 6)]
G=nx.Graph(E); n=7
D=sp.Matrix(n,n,lambda i,j: nx.shortest_path_length(G,i,j))
z=sp.symbols('z0:6')
zz=list(z)+[-sum(z)]
Q=sp.expand(-sum(zz[i]*zz[j]*D[i,j] for i in range(n) for j in range(n)))
print("Q =",Q)
# greedy completing squares
rem=Q; terms=[]
for v in z:
    c=sp.Poly(rem,v).coeff_monomial(v**2) if rem!=0 else 0
    if c==0: continue
    lin=sp.diff(rem,v)/(2*c)
    terms.append((c,sp.expand(lin)))
    rem=sp.expand(rem-c*lin**2)
print("remainder",rem)
for c,l in terms: print(c,"*(",l,")^2")
