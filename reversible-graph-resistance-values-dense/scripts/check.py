import networkx as nx, numpy as np
from fractions import Fraction as F
def Rpi(G):
    n=G.number_of_nodes(); L=nx.laplacian_matrix(G,sorted(G)).toarray().astype(float)
    Lp=np.linalg.pinv(L); d=np.diag(Lp); R=d[:,None]+d[None,:]-2*Lp
    deg=np.array([G.degree(v) for v in sorted(G)]); m=G.number_of_edges()
    Rd=R@deg; return Rd/(2*m)
def lex(G,H): return nx.lexicographic_product(G,H)
for a,b in [(2,5),(3,4),(2,7),(4,9)]:
    G=lex(nx.cycle_graph(b),nx.complete_graph(a)); r=Rpi(G)
    f=F(b*b-1,6*a*a*b)+F(2*(a-1),3*a*a)
    print(a,b,r.min(),r.max(),float(f),f)
