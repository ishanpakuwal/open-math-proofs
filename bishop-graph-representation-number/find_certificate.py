# generic column-insertion certificate search for strip graphs with period-2 column vertex sets
import sys,itertools,json
from pysat.solvers import Cadical153
m=int(sys.argv[1]); WIN=int(sys.argv[2]); NS=int(sys.argv[3]); KIND=sys.argv[4]; k=3
def rows_of(par):   # vertex rows of a column with parity par
    if KIND=='bishopW': return [r for r in range(m) if (r+par)%2==0]
    return list(range(m))
def adj(r,c,r2,c2):
    dc=abs(c-c2)
    if KIND.startswith('bishop'): return dc>0 and abs(r-r2)==dc
    if KIND=='king': return max(abs(r-r2),dc)==1
S=Cadical153(); cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
class Order:
    def __init__(s,items):
        s.items=items; s.v={}
        for x,y in itertools.combinations(items,2): s.v[(x,y)]=nv()
        for x,y,z in itertools.permutations(items,3): S.add_clause([-s.lt(x,y),-s.lt(y,z),s.lt(x,z)])
    def lt(s,x,y): return s.v[(x,y)] if (x,y) in s.v else -s.v[(y,x)]
def AND(l):
    x=nv()
    for a in l: S.add_clause([-x,a])
    S.add_clause([x]+[-a for a in l]); return x
def OR(l):
    x=nv()
    for a in l: S.add_clause([x,-a])
    S.add_clause([-x]+l); return x
def altc(O,u,v,a):
    U=[O.lt(u+(i,),v+(i,)) for i in range(k)]+[O.lt(v+(i,),u+(i+1,)) for i in range(k-1)]
    W=[O.lt(v+(i,),u+(i,)) for i in range(k)]+[O.lt(u+(i,),v+(i+1,)) for i in range(k-1)]
    if a: S.add_clause([AND(U),AND(W)])
    else: S.add_clause([-AND(U)]); S.add_clause([-AND(W)])
# state s: window columns j=0..WIN-1 with absolute parity (s+j)%2; items (j,r,i)
def wcells(s): return [(j,r,i) for j in range(WIN) for r in rows_of((s+j)%2) for i in range(k)]
P=[Order(wcells(s)) for s in range(NS)]
T=[]
for s in range(NS):
    cs=wcells(s); Ts={}
    for p in cs:
        for q in cs:
            if p!=q:
                t=nv(); Ts[(p,q)]=t; S.add_clause([-t,P[s].lt(p,q)])
                for z in cs:
                    if z not in (p,q): S.add_clause([-t,-P[s].lt(p,z),-P[s].lt(z,q)])
    T.append(Ts)
    verts=sorted(set((j,r) for j,r,i in cs))
    for (j,r) in verts:
        for i in range(k-1): S.add_clause([P[s].lt((j,r,i),(j,r,i+1))])
    for u,v in itertools.combinations(verts,2): altc(P[s],u,v,adj(u[1],u[0],v[1],v[0]))
def merge(s):
    so=(s+1)%NS
    old=wcells(s); npar=(s+WIN)%2
    new=[('z',r,i) for r in rows_of(npar) for i in range(k)]
    mk=[('m',)+c for c in old]+[('m','s')]
    O=Order(old+new+mk)
    for a,b in itertools.combinations(old,2):
        p,q=O.lt(a,b),P[s].lt(a,b); S.add_clause([-p,q]); S.add_clause([p,-q])
    for p in old:
        mp=('m',)+p; S.add_clause([O.lt(p,mp)])
        for q in old:
            if q!=p: S.add_clause([-O.lt(p,q),O.lt(mp,q)])
    for q in old: S.add_clause([O.lt(('m','s'),q)])
    act={('m','s'):None}
    for p in old: act[('m',)+p]=-OR([T[s][(p,q)] for q in old if q!=p])
    nv_=sorted(set((r) for _,r,i in new))
    for r in nv_:
        for i in range(k-1): S.add_clause([O.lt(('z',r,i),('z',r,i+1))])
    overts=sorted(set((j,r) for j,r,i in old))
    for r in nv_:
        for (j,r2) in overts: altc(O,(j,r2),('z',r),adj(r2,j,r,WIN))
        for r2 in nv_:
            if r2>r: altc(O,('z',r),('z',r2),adj(r,WIN,r2,WIN))
    def noact(a,b):
        l=[]
        for mm in mk:
            bet=AND([O.lt(a,mm),O.lt(mm,b)])
            l.append(-bet if act[mm] is None else OR([-bet,-act[mm]]))
        return AND(l)
    for r in nv_: S.add_clause([noact(('z',r,i),('z',r,i+1)) for i in range(k-1)])
    def ren(a):  # state so cell -> merge item
        j=a[0]
        return (j+1,)+a[1:] if j+1<WIN else ('z',)+a[1:]
    cso=wcells(so)
    for a,b in itertools.combinations(cso,2):
        p,q=P[so].lt(a,b),O.lt(ren(a),ren(b)); S.add_clause([-p,q]); S.add_clause([p,-q])
    for (p,q),t in T[so].items():
        a,b=ren(p),ren(q); S.add_clause([-t,O.lt(a,b)])
        for z in old+new:
            if z not in (a,b): S.add_clause([-t,-O.lt(a,z),-O.lt(z,b)])
        S.add_clause([-t,noact(a,b)])
    return O,old,new,mk
Ms=[merge(s) for s in range(NS)]
r=S.solve(); print(m,WIN,NS,KIND,'SAT' if r else 'UNSAT',flush=True)
if r and len(sys.argv)>5:
    Mod=set(l for l in S.get_model() if l>0)
    from functools import cmp_to_key
    def word(O,items):
        def cmp(x,y):
            l=O.lt(x,y); return -1 if (l>0 and l in Mod) or (l<0 and -l not in Mod) else 1
        return sorted(items,key=cmp_to_key(cmp))
    cert={'m':m,'WIN':WIN,'NS':NS,'KIND':KIND,'P':[[list(x) for x in word(P[s],wcells(s))] for s in range(NS)],
      'T':[[[list(p),list(q)] for (p,q),t in T[s].items() if t in Mod] for s in range(NS)],
      'M':[[list(x) for x in word(O,old+new+mk)] for (O,old,new,mk) in Ms]}
    json.dump(cert,open(sys.argv[5],'w'))
