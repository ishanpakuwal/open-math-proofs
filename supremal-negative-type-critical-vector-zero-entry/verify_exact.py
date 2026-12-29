import networkx as nx, sympy as sp
E=[(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (5, 6)]
G=nx.Graph(E); n=7
D=sp.Matrix(n,n,lambda i,j: nx.shortest_path_length(G,i,j))
print(D)
print("det",D.det())
a=D.solve(sp.ones(n,1)); print("D^-1 1 =",a.T, "sum",sum(a))
al=sp.Matrix([1,1,1,1,-2,-2,0])
print("D*al",(D*al).T)
# CND check: basis of sum-zero
B=sp.Matrix(n,n-1,lambda i,j: 1 if i==j else (-1 if i==n-1 else 0))
M=-(B.T*D*B)
print("eig of -B^T D B:",[sp.nsimplify(e) for e in M.eigenvals()])
print("charpoly",sp.factor(M.charpoly().as_expr()))
d2=sum(al[i]*al[j]*(2 if D[i,j]==2 else 0) for i in range(n) for j in range(n))
print("sum over d=2 pairs alpha_i alpha_j * 2 =",d2)
