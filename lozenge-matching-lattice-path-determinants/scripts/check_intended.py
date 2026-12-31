# Random balanced subregions: compare |det Z(T)| with |det N_L(T)| (paths inside L(T)).
# Keeps only cases with at least one tiling (perm Z > 0 checked via det or matching).
exec(open('cn3.py').read().split("random.seed(5)")[0])
import random, sys
import networkx as nx
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 0)
tested=nz=mis=0
for trial in range(4000):
    d=random.randint(4,8)
    U,D=setup(d)
    pu=random.uniform(0.6,0.95)
    Tu={u for u in U if random.random()<pu}
    Dl=list(D); random.shuffle(Dl)
    if len(Tu)>len(D): continue
    Td=set(Dl[:len(Tu)])
    G=nx.Graph(); G.add_nodes_from([('u',u) for u in Tu]+[('d',v) for v in Td])
    for u in Tu:
        for i in range(3):
            v=list(u); v[i]-=1; v=tuple(v)
            if v in Td: G.add_edge(('u',u),('d',v))
    M=nx.bipartite.maximum_matching(G,top_nodes=[('u',u) for u in Tu])
    if len(M)//2!=len(Tu): continue   # no tiling
    Ul=sorted(Tu); Dl2=sorted(Td)
    Z=sp.Matrix(len(Ul),len(Dl2),lambda i,j: 1 if sum(abs(x-y) for x,y in zip(Ul[i],Dl2[j]))==1 else 0)
    Np=Nprime(d,Tu,Td)
    if Np is None: continue
    tested+=1
    dz,dn=abs(Z.det(method='bareiss')),abs(Np.det(method='bareiss'))
    if dz: nz+=1
    if dz!=dn: mis+=1; print('MISMATCH',d,dz,dn)
print('tileable regions tested',tested,'nonzero det',nz,'mismatch',mis)
