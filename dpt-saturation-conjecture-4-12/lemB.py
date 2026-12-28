import sys, itertools
from pysat.formula import IDPool
from pysat.solvers import Cadical153
m=int(sys.argv[1]); fams=sys.argv[2].split(',')
P={(0,0,0),(1,1,0),(1,0,1),(0,1,1),(1,1,1)}
V=[v for v in itertools.product((0,1),repeat=m) if 0<sum(v)<m]
idx={v:i+1 for i,v in enumerate(V)}
def pats(a,b,c): return {(a[j],b[j],c[j]) for j in range(m)}
pool=IDPool(start_from=len(V)+1); cl=[]
for a,b,c in itertools.combinations(V,3):
    if P<=pats(a,b,c): cl.append([-idx[a],-idx[b],-idx[c]])
for j,k in itertools.combinations(range(m),2):
    cl.append([idx[v] for v in V if v[j]!=v[k]])
from pysat.card import CardEnc,EncType
cl+=CardEnc.atleast([idx[v] for v in V],bound=3,vpool=pool,encoding=EncType.seqcounter).clauses
miss={}
for a,b,c in itertools.permutations(V,3):
    mm=P-pats(a,b,c)
    if len(mm)==1: miss[(a,b,c)]=next(iter(mm))
# a test column is a function f: V->{0,1} (restricted to R). Condition: if f|R is not a column then exists 4-triple X in R with f|X = p_X.
def addtest(f, guard=None, name=None):
    # guard: list of literals that must all be true for the test to apply (the defining rows present)
    lits=[-g for g in (guard or [])]
    for j in range(m):
        e=pool.id(('eq',name,j)); lits.append(e)
        for w in V:
            if f(w)!=w[j]: cl.append([-e,-idx[w]])
    for (a,b,c),p in miss.items():
        if a<b<c and (f(a),f(b),f(c))==p:
            ww=pool.id(('w',name,a,b,c)); lits.append(ww); cl.extend([[-ww,idx[a]],[-ww,idx[b]],[-ww,idx[c]]])
    cl.append(lits)
if 'empty' in fams: addtest(lambda w:0,name='E')
if 'full' in fams: addtest(lambda w:1,name='F')
if 'single' in fams:
    for v in V: addtest(lambda w,v=v:int(w==v),[idx[v]],('s',v))
if 'cosingle' in fams:
    for v in V: addtest(lambda w,v=v:int(w!=v),[idx[v]],('cs',v))
if 'comp' in fams:
    for j in range(m): addtest(lambda w,j=j:1-w[j],name=('c',j))
if 'flip' in fams:
    for v in V:
        for j in range(m): addtest(lambda w,v=v,j=j:(1-w[j]) if w==v else w[j],[idx[v]],('f',v,j))
if 'union' in fams:
    for j,k in itertools.combinations(range(m),2):
        addtest(lambda w,j=j,k=k:w[j]|w[k],name=('u',j,k)); addtest(lambda w,j=j,k=k:w[j]&w[k],name=('i',j,k))
if 'xor' in fams:
    for j,k in itertools.combinations(range(m),2):
        addtest(lambda w,j=j,k=k:w[j]^w[k],name=('x',j,k))
s=Cadical153(bootstrap_with=cl); r=s.solve()
print(m,fams,r, sorted(v for v in V if s.get_model()[idx[v]-1]>0) if r else '')
