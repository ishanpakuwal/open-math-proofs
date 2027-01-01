import numpy as np, networkx as nx, itertools
exec(open('dec.py').read().split('# random search')[0])
G=nx.from_graph6_bytes(b'FUz^o'); Gd=G.copy(); Gd.remove_edge(0,4)
FA=nx.Graph(EF)
gm=nx.isomorphism.GraphMatcher(Gd,FA); m=next(gm.isomorphisms_iter())  # G label -> FqL label
print('map',m, 'edge04 ->',(m[0],m[4]))
y7=np.load('y7.npy')
subsG,idxG,_=build(7,4)
# build y in FqL labels
y=np.zeros(len(subs))
for T,i in idxG.items():
    T2=tuple(sorted(m[v] for v in T)); y[idx[T2]]=y7[i]
ok,res=feas(y); print('free s feasible?',ok)
# fix s12 = y[(1,2)] (requires image of 04 = (1,2))
e=tuple(sorted((m[0],m[4]))); print('image',e)
rhs=Cst+Y@y
res=linprog([0],A_ub=-S[:,1:2],b_ub=rhs+S[:,0]*y[idx[(1,2)]],bounds=[(None,None)],method='highs')
print('fixed s12 feasible?',res.status==0)
