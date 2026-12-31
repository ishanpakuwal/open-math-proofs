import itertools, sys
from collections import deque
def mul(a,b): return tuple(a[b[i]] for i in range(len(b)))  # (a*b)(i)=a(b(i))
def inv(a):
    r=[0]*len(a)
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
def gen_group(S):
    e=tuple(range(len(S[0]))); seen={e}; q=[e]
    while q:
        x=q.pop()
        for s in S:
            y=mul(x,s)
            if y not in seen: seen.add(y); q.append(y)
    return seen
def analyze(name,S,i0):
    W=gen_group(S); e=tuple(range(len(S[0])))
    s0=S[i0]; R=[mul(s0,s) for j,s in enumerate(S) if j!=i0]
    G=R+[inv(r) for r in R]
    # W+ via BFS from e with generators G; distance = length
    L={e:0}; dq=deque([e])
    while dq:
        x=dq.popleft()
        for g in G:
            y=mul(g,x)
            if y not in L: L[y]=L[x]+1; dq.append(y)
    Wp=list(L)
    # reflections T = conjugates of S
    T={mul(mul(w,s),inv(w)) for w in W for s in S}
    That={mul(mul(w,s),inv(w)) for w in W for j,s in enumerate(S) if j!=i0}
    P={mul(t,s0) for t in That}
    PL={w:frozenset(p for p in P if L[mul(p,w)]<L[w]) for w in Wp}
    # 2.5.7
    from collections import Counter
    c=Counter(PL.values()); dup=sum(1 for v in c.values() if v>1)
    # left weak order: closure of w -> r w with L+1
    up={w:[mul(g,w) for g in G if L[mul(g,w)]==L[w]+1] for w in Wp}
    def closure(edges):
        below={}
        order=sorted(Wp,key=lambda w:L[w])
        abv={w:set() for w in Wp}
        for w in sorted(Wp,key=lambda w:-L[w]):
            s={w}
            for y in edges[w]: s|=abv[y]
            abv[w]=s
        return abv  # abv[w] = set of elements >= w
    LW=closure(up)
    upS={w:[mul(p,w) for p in P if L[mul(p,w)]>L[w]] for w in Wp}
    # strong closure: edges increase L so DAG
    LS=closure(upS)
    # 2.6.2 (left version with P_L and left weak): P_L(v) ⊆ P_L(u) => v <=LW u ?  (paper states right weak with P_L; test both)
    RWup={w:[mul(w,g) for g in G if L[mul(w,g)]==L[w]+1] for w in Wp}
    RW=closure(RWup)
    f262L=sum(1 for v in Wp for u in Wp if PL[v]<=PL[u] and u not in LW[v])
    f262R=sum(1 for v in Wp for u in Wp if PL[v]<=PL[u] and u not in RW[v])
    # 2.6.3 graded strong: covers in LS
    def covers(abv):
        cv=[]
        for w in Wp:
            for y in abv[w]:
                if y==w: continue
                if not any(z!=w and z!=y and y in abv[z] for z in abv[w]): cv.append((w,y))
        return cv
    cvS=covers(LS); ng=sum(1 for (w,y) in cvS if L[y]!=L[w]+1)
    # 2.6.4 meet semilattice for LW
    below={w:{v for v in Wp if w in LW[v]} for w in Wp}
    nomeet=0
    for a,b in itertools.combinations(Wp,2):
        c_=below[a]&below[b]
        mx=[x for x in c_ if not any(y!=x and y in LW[x] for y in c_)]
        if len(mx)!=1: nomeet+=1
    print(name,'s0=',i0,'|W+|',len(Wp),'|P|',len(P),'2.5.7 dupPL',dup,'2.6.2 fails L/R',f262L,f262R,'strong nongraded covers',ng,'weak nonmeet pairs',nomeet,flush=True)
def typeA(n):
    S=[]
    for i in range(n):
        p=list(range(n+1)); p[i],p[i+1]=p[i+1],p[i]; S.append(tuple(p))
    return S
def dihedral(m):
    # act on 2m points? use permutation of Z_m vertices: reflections of m-gon
    s0=tuple((-i)%m for i in range(m)); s1=tuple((1-i)%m for i in range(m)); return [s0,s1]
def typeB(n):
    # signed perms on 2n points: i -> index, -i -> n+i
    S=[]
    p=list(range(2*n)); p[0],p[n]=p[n],p[0]; S.append(tuple(p))
    for i in range(n-1):
        p=list(range(2*n)); p[i],p[i+1]=p[i+1],p[i]; p[n+i],p[n+i+1]=p[n+i+1],p[n+i]; S.append(tuple(p))
    return S
for m in [3,5,7]: analyze('I2(%d)'%m,dihedral(m),0)
for n in [3,4]:
    for i0 in range((n+1)//2): analyze('A%d'%n,typeA(n),i0)
for i0 in [1,2]: analyze('B3',typeB(3),i0)
