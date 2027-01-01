import pickle,os
from lst import elems
def load(n,t):
    f=f'/tmp/H_{n}_{t}.pkl'
    if os.path.exists(f): return pickle.load(open(f,'rb'))
    d=dict(elems(n,t)); pickle.dump(d,open(f,'wb')); return d
def full(w):
    n=len(w); return [-w[i] for i in reversed(range(n))]+list(w)
def succ(v): return 1 if v==-1 else v+1
def arcs(w):
    F=full(w); pos={v:i for i,v in enumerate(F)}; n=len(w)
    D=sum(1 for v in F if v!=n and pos[succ(v)]<pos[v])
    return (D+(1 if pos[1]<pos[-1] else 0))//2
def predicted(s,t):
    m=len(s); n=m+1; out=[]
    # plus: q in t+1..n (1-indexed gap before position q; q=n end)
    for q in range(t+1,n+1):
        suf=s[q-1:]; L=len(suf)
        if set(suf)==set(range(n-L,n)): out.append((q,'+'))
    top=[i for i in range(m) if abs(s[i])==m][0]+1; sg=s[top-1]>0
    if sg and top<=t: out.append((t+1,'-'))
    elif sg and t==0: out.append((1,'-'))
    elif not sg:
        for q in range(t+1,top+2): out.append((q,'-'))
    return sorted(out)
bad=0
for n in range(2,7):
  for t in range(0,n):
    H=load(n,t); Hm=load(n-1,t) if n-1>=max(t,1) else None
    if Hm is None: continue
    for w,c in H.items():
        if arcs(w)!=c: bad+=1
    act={}
    for w,c in H.items():
        p=[i for i in range(n) if abs(w[i])==n][0]
        if p<t: continue
        s=tuple(x for x in w if abs(x)!=n)
        F=full(w); d=int(F.index(n)<F.index(n-1))
        if c-Hm[s]!=d: bad+=1
        act.setdefault(s,[]).append((p+1,'+' if w[p]>0 else '-'))
    for s in Hm:
        if sorted(act.get(s,[]))!=predicted(s,t): bad+=1; print('ins',n,t,s,sorted(act.get(s,[])),predicted(s,t)) if bad<5 else 0
print('bad',bad)
