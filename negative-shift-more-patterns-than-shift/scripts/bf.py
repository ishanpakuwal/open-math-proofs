from itertools import permutations
def hat(p):
    n=len(p); h=[None]*(n+1)
    for i in range(n-1): h[p[i]]=p[i+1]
    return [h[v] for v in range(1,n+1)]  # None at position p[-1]
def desasc(w):
    v=[x for x in w if x is not None]
    d=sum(1 for i in range(len(v)-1) if v[i]>v[i+1]); return d,len(v)-1-d
def epsp(p):
    n=len(p); return 1 if (p[-2],p[-1]) in ((2,1),(n-1,n)) else 0
def collapsed(p):
    n=len(p); pn=p[-1]
    if pn in (1,n): return False
    pos={v:i+1 for i,v in enumerate(p)}
    X=pos[pn+1]; Y=pos[pn-1]
    for (x,y) in ((X,Y),(Y,X)):
        if n-x==2*(n-y) and (n-y)%2==1:
            if all(p[x+j-1]-p[y+j-1]==(-1)**j for j in range(1,n-y+1)): return True
    return False
def cornered(p):
    n=len(p); return n>=3 and (tuple(p[-3:])==(n-1,1,n) or tuple(p[-3:])==(2,n,1))
def Np(p): d,a=desasc(hat(p)); return 1+d+epsp(p)
def Nm(p): d,a=desasc(hat(p)); return 1+a+(1 if cornered(p) or collapsed(p) else 0)
def collapsed2(p,variant):
    n=len(p); pn=p[-1]
    if pn in (1,n): return False
    pos={v:i+1 for i,v in enumerate(p)}
    X=pos[pn+1]; Y=pos[pn-1]
    for (x,y,s) in ((X,Y,1),(Y,X,variant)):
        if n-x==2*(n-y) and (n-y)%2==1:
            if all(s*(p[x+j-1]-p[y+j-1])==(-1)**j for j in range(1,n-y+1)): return True
    return False
def Nm2(p,v): d,a=desasc(hat(p)); return 1+a+(1 if cornered(p) or collapsed2(p,v) else 0)
