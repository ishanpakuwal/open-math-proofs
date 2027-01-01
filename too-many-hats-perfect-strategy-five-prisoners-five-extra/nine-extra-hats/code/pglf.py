# field-generic: q prime or 9
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from collections import Counter
q=int(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else 'pgl'
if q==9:
    def ix(a,b): return 3*(a%3)+(b%3)
    def mul(x,y): a,b=divmod(x,3);c,d=divmod(y,3); return ix(a*c-b*d,a*d+b*c)
    def add(x,y): return ix(x//3+y//3,x%3+y%3)
    def neg(x): return ix(-(x//3),-(x%3))
    ONE=ix(1,0)
else:
    mul=lambda x,y:x*y%q; add=lambda x,y:(x+y)%q; neg=lambda x:(-x)%q; ONE=1
sub=lambda x,y:add(x,neg(y))
INV={x:y for x in range(1,q) for y in range(1,q) if mul(x,y)==ONE}
sq={mul(x,x) for x in range(1,q)}
INF=q; ZERO=0
pts=[x for x in range(q) if x not in (ZERO,ONE)]
def mob(a,b,c,d,z):  # (az+b)/(cz+d)
    if z==INF: return INF if c==0 else mul(a,INV[c])
    num=add(mul(a,z),b); den=add(mul(c,z),d)
    if den==0: return INF
    return mul(num,INV[den])
def normmap(t0,t1,t2):
    # find matrix (a,b,c,d) with t0->INF, t1->0, t2->1; return matrix
    # g(z)=((z-t1)(t2-t0))/((z-t0)(t2-t1)) => a=(t2-t0), b=-t1(t2-t0), c=(t2-t1), d=-t0(t2-t1)
    if t0==INF: a,b,c,d=ONE,neg(t1),0,sub(t2,t1)
    elif t1==INF: a,b,c,d=0,sub(t2,t0),ONE,neg(t0)
    elif t2==INF: a,b,c,d=ONE,neg(t1),ONE,neg(t0)
    else:
        A=sub(t2,t0); C=sub(t2,t1)
        a,b,c,d=A,neg(mul(t1,A)),C,neg(mul(t0,C))
    return a,b,c,d
def cls(t):
    a,b,c,d=normmap(t[0],t[1],t[2])
    assert mob(a,b,c,d,t[0])==INF and mob(a,b,c,d,t[1])==0 and mob(a,b,c,d,t[2])==ONE
    x,y=mob(a,b,c,d,t[3]),mob(a,b,c,d,t[4])
    if mode=='pgl': return (x,y)
    det=sub(mul(a,d),mul(b,c)); return (x,y,det in sq)
keys=[(x,y) for x in pts for y in pts if x!=y]
if mode=='psl': keys=[k+(e,) for k in keys for e in (True,False)]
var={k:i+1 for i,k in enumerate(keys)}
s=Cadical153(); top=len(var)
import itertools
# line reps: for PSL, fixed 4 entries up to PSL: reps (INF,0,1,z) and (INF,0,ns,z') -> use all (INF,0,u,z) with u in {1, nonsquare}
us=[ONE] if mode=='pgl' else [ONE,[x for x in range(1,q) if x not in sq][0]]
nl=0
for p in range(5):
    fixed=[i for i in range(5) if i!=p]
    for u in us:
        for z in range(q+1):
            if z in (INF,0,u): continue
            base=dict(zip(fixed,[INF,0,u,z])); mem=[]
            for w in range(q+1):
                if w in base.values(): continue
                mem.append(var[cls([base.get(i,w) for i in range(5)])])
            nl+=1
            for l,m in Counter(mem).items():
                if m>1: s.add_clause([-l])
            enc=CardEnc.equals(lits=sorted(set(mem)),bound=1,top_id=top,encoding=EncType.seqcounter); top=max(top,enc.nv)
            for c in enc.clauses: s.add_clause(c)
r=s.solve(); print('q',q,mode,'k',q-4,'vars',len(var),'lines',nl,'SAT' if r else 'UNSAT',flush=True)
if r:
    m=set(l for l in s.get_model() if l>0); sol=[k for k,l in var.items() if l in m]
    print(sorted(sol)); open(f'sol_{mode}_{q}.txt','w').write(repr(sorted(sol)))
