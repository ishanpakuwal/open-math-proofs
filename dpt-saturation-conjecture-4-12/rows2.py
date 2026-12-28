# Lemma B search: F=[T30,T32,T33]; no F-saturated simple matrix with m<=6 columns and n>=nmin distinct nonconstant rows?
import sys, itertools
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
m=int(sys.argv[1]); nmin=int(sys.argv[2])
P={(0,0,0),(1,1,0),(1,0,1),(0,1,1),(1,1,1)}
V=[v for v in itertools.product((0,1),repeat=m) if 0<sum(v)<m]
idx={v:i+1 for i,v in enumerate(V)}
def pats(a,b,c): return {(a[j],b[j],c[j]) for j in range(m)}
bad=[];four={}
for a,b,c in itertools.combinations(V,3):
    s=pats(a,b,c)
    # patterns are ordered by (a,b,c); P is symmetric under permutation so fine
    miss=P-s
    if not miss: bad.append((a,b,c))
    elif len(miss)==1: four[(a,b,c)]=next(iter(miss))
pool=IDPool(start_from=len(V)+1)
cl=[[-idx[a],-idx[b],-idx[c]] for a,b,c in bad]
for j,k in itertools.combinations(range(m),2):
    cl.append([idx[v] for v in V if v[j]!=v[k]])

# local flip conditions
VS=set(V)
for v in V:
    for j in range(m):
        lits=[-idx[v]]
        for k in range(m):
            if k!=j and v[k]!=v[j]:
                e=pool.id(('e',v,j,k)); lits.append(e)
                for w in V:
                    if w!=v and w[j]!=w[k]: cl.append([-e,-idx[w]])
        for a,b in itertools.combinations([w for w in V if w!=v],2):
            tri=(v,a,b)
            sp=pats(v,a,b); miss=P-sp
            if len(miss)!=1: continue
            p=next(iter(miss))
            tr=(1-v[j],a[j],b[j])
            if tr==p:
                ww=pool.id(('w',v,j,a,b)); lits.append(ww)
                cl.append([-ww,idx[a]]); cl.append([-ww,idx[b]])
        cl.append(lits)
card=CardEnc.atleast([idx[v] for v in V],bound=nmin,vpool=pool,encoding=EncType.seqcounter)
s=Cadical153(bootstrap_with=cl+card.clauses)
it=0
while s.solve():
    it+=1
    R=[v for v in V if s.get_model()[idx[v]-1]>0]
    # inner: find T subset of R, not a column, avoiding all 4-triples
    ri={v:i+1 for i,v in enumerate(R)}
    icl=[]
    Rs=set(R)
    for (a,b,c),p in four.items():
        if a in Rs and b in Rs and c in Rs:
            icl.append([(-ri[w] if bit else ri[w]) for w,bit in zip((a,b,c),p)])
    for j in range(m):
        icl.append([(-ri[w] if w[j] else ri[w]) for w in R])
    t=Cadical153(bootstrap_with=icl)
    if t.solve():
        s.add_clause([idx[v] for v in V if v not in Rs]+[-idx[v] for v in R])
    else:
        print('SATURATED', len(R), R); sys.stdout.flush(); 
        s.add_clause([idx[v] for v in V if v not in Rs]+[-idx[v] for v in R])
    t.delete()
    if it%1000==0: print('it',it,len(R)); sys.stdout.flush()
print('done m',m,'nmin',nmin,'iterations',it)
