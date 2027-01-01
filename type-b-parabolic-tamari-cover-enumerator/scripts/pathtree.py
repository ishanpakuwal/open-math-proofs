import itertools
from collections import Counter
def paths(a,b):
    for pos in itertools.combinations(range(a+b),a):
        w=['N']*(a+b)
        for p in pos: w[p]='E'
        yield ''.join(w)
def runs(w):
    r=[]
    for ch in w:
        if r and r[-1][0]==ch: r[-1][1]+=1
        else: r.append([ch,1])
    return r
def c(w): return w.count('EN')
def lab(w,t):
    R=runs(w)
    if w[-1]=='E': return ('Y', R[-1][1]+(2 if t==0 else 1))
    if t>0:
        m=0
        for ch,l in reversed(R):
            if ch=='N':
                if l==1: m+=1
                else: break
        return ('X',m+2)
    Er=[l for ch,l in R if ch=='E']; q=0
    for l in reversed(Er):
        if l==1: q+=1
        else: break
    return ('X', 2+len(Er) if q==len(Er) else 3+q)
def dl(w,i): return w[:i]+w[i+1:]
def parent(z,t):
    R=runs(z)
    if z[-1]=='E':
        s=R[-1][1]; i=len(z)-s-1  # index of N before trailing run
        return dl(z[:len(z)-1],i) if True else None   # delete that N and one E
    if z.endswith('NN'):
        if t>0: return None
        # shorten first long E-run from end, drop final N
        pos=len(z)
        for ch,l in reversed(R):
            pos-=l
            if ch=='E' and l>=2: return dl(z[:-1],pos)
        raise Exception('orphan')
    # ends EN
    if R[-2][1]==1: return z[:-2]
    if t==0: return dl(z[:-1],len(z)-2)
    m=0; pos=len(z)
    for ch,l in reversed(R):
        pos-=l
        if ch=='N':
            if l==1: m+=1
            else: break
    # pos now index of start of N-run m+1 from end (or leading run) ; find that run
    # recompute: walk runs
    cnt=0; pos=len(z); idx=None
    for ch,l in reversed(R):
        pos-=l
        if ch=='N':
            cnt+=1
            if cnt==m+1: idx=pos;break
    y=dl(z,len(z)-2)  # remove one E of last E-run (index len-2 is E)
    return dl(y,idx)
def rules(ty,k,t):
    if t>0:
        if ty=='X': return sorted([('Y',2,0)]+[('X',j,0) for j in range(3,k+1)]+[('X',k+1,1)])
        return sorted([('Y',j,1) for j in range(2,k+1)]+[('Y',k+1,0)])
    if ty=='X': return sorted([('X',3,0),('Y',3,0)]+[('X',j,0) for j in range(4,k+1)]+[('X',k+1,1)])
    return sorted([('X',3,1),('Y',3,1)]+[('Y',j,1) for j in range(4,k+1)]+[('Y',k+1,0)])
bad=0
for t in range(0,4):
  for n in range(max(t,1),t+7):
    kids={}
    for z in paths(n+1-t,n+1+t):
        p=parent(z,t)
        if p is None: continue
        kids.setdefault(p,[]).append(z)
    for w in paths(n-t,n+t):
        ty,k=lab(w,t)
        got=sorted(lab(z,t)+(c(z)-c(w),) for z in kids.get(w,[]))
        if got!=rules(ty,k,t):
            bad+=1
            if bad<5: print(t,n,w,ty,k,got)
    if t>0:
        roots=[z for z in paths(n+1-t,n+1+t) if z.endswith('NN')]
        if any(lab(z,t)!=('X',2) for z in roots): print('rootlab bad')
    if t==0 and n==1:
        print('base', sorted((w,lab(w,0),c(w)) for w in paths(1,1)))
print('bad',bad)
