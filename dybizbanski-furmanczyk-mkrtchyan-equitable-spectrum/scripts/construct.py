# Constructive check of the level-by-level equitable colouring of B_l(n,k) with t >= n colours
# (Dybizbanski-Furmanczyk-Mkrtchyan, Question 3.6). Builds the colouring exactly as in the proof
# (max-flow per level, round-robin split into cliques) and verifies properness and equitability.
import sys, itertools
from ortools.graph.python import max_flow
def build(l,n,k,t):
    m=(k-1)*(n-1)
    col={}; cliques=[]; nv=n
    for i in range(n): col[i]=i          # root clique: colours 0..n-1
    cliques.append(list(range(n)))
    leaves=list(range(n))
    for h in range(2,l+1):
        P=len(leaves); Nold=len(col); Nnew=Nold+m*P
        a=[0]*t
        for v in col: a[col[v]]+=1
        tau,rT=divmod(Nnew,t)
        aceil=[j for j in range(t) if a[j]==max(a)] if max(a)!=min(a) else []
        others=[j for j in range(t) if j not in aceil]
        Tceil=(aceil+others)[:rT] if rT>=len(aceil) else aceil[:rT]
        T=[tau+(1 if j in Tceil else 0) for j in range(t)]
        y=[T[j]-a[j] for j in range(t)]
        assert min(y)>=0 and max(y)-min(y)<=1, (y,)
        mf=max_flow.SimpleMaxFlow(); S=0; SNK=1
        pn=lambda idx: 2+idx; cn=lambda j: 2+P+j
        arcs={}
        for idx,v in enumerate(leaves):
            mf.add_arc_with_capacity(S,pn(idx),m)
            for j in range(t):
                if j!=col[v]: arcs[(idx,j)]=mf.add_arc_with_capacity(pn(idx),cn(j),k-1)
        for j in range(t): mf.add_arc_with_capacity(cn(j),SNK,y[j])
        assert mf.solve(S,SNK)==mf.OPTIMAL and mf.optimal_flow()==m*P, 'flow fails'
        newleaves=[]
        for idx,v in enumerate(leaves):
            ms=[]
            for j in range(t):
                if (idx,j) in arcs: ms+= [j]*mf.flow(arcs[(idx,j)])
            ms.sort(); groups=[[] for _ in range(k-1)]
            for pos,c in enumerate(ms): groups[pos%(k-1)].append(c)
            for g in groups:
                cl=[v]
                for c in g:
                    col[nv]=c; cl.append(nv); newleaves.append(nv); nv+=1
                cliques.append(cl)
        leaves=newleaves
    # verify
    for cl in cliques:
        assert len(cl)==n and len(set(col[v] for v in cl))==n, 'not proper'
    cnt=[0]*t
    for v in col: cnt[col[v]]+=1
    return len(col), max(cnt)-min(cnt)
fails=0; tested=0
for n in range(2,6):
  for k in range(2,6):
    for l in range(1,5):
      m=(k-1)*(n-1); N=n*sum(m**i for i in range(l))
      if N>20000: continue
      for t in range(n, min(N, 3*k*(n-1)+3)+1):
        nv,spread=build(l,n,k,t); tested+=1
        if spread>1: fails+=1; print('FAIL',n,k,l,t,spread)
print('tested',tested,'fails',fails)
