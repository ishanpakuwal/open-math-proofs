import itertools,sys
from pysat.solvers import Cadical153
d=int(sys.argv[1]); N=1<<d
V={}
def le(a,b):
    if a==b: return None  # true
    if a==0: return None
    if b==0: return False
    if (a,b) not in V: V[(a,b)]=len(V)+1
    return V[(a,b)]
for a in range(N):
    for b in range(N): le(a,b)
cl=[]
def L(a,b): # literal or True/False
    return le(a,b)
def add(c):
    out=[]
    for l in c:
        if l is True: return
        if l is False: continue
        out.append(l)
    cl.append(out)
def lit(a,b,neg=False):
    v=le(a,b)
    if v is None: v=True
    if v is True: return (False if neg else True)
    if v is False: return (True if neg else False)
    return -v if neg else v
for a in range(1,N):
    for b in range(1,N):
        if a!=b: add([lit(a,b,True),lit(b,a,True)])  # antisym
        for c in range(N):
            if len({a,b,c})==3 or True:
                # trans a<=b, b<=c -> a<=c
                if a!=b and b!=c: add([lit(a,b,True),lit(b,c,True),lit(a,c)])
for a in range(N):
    for b in range(N):
        for c in range(N):
            # (*) b<=a, c<=a -> b+c <= a
            add([lit(b,a,True),lit(c,a,True),lit(b^c,a)])
            # (**) a<=b, a<=c -> a <= a+b+c
            add([lit(a,b,True),lit(a,c,True),lit(a,a^b^c)])
par=lambda f,x: bin(f&x).count('1')%2
base=list(cl)
found=False
for a in range(1,N):
    for b in range(N):
        if a==b: continue
        cl2=list(base); 
        nb=lit(a,b,True)
        if nb is False: continue
        if nb is not True: cl2.append([nb])
        ok=True
        for f in range(N):
            if par(f,a)==1 and par(f,b)==0:
                c=[]
                for x in range(N):
                    for y in range(N):
                        if par(f,x)==1 and par(f,y)==0:
                            l=lit(x,y)
                            if l is True: c=None;break
                            if l is not False: c.append(l)
                    if c is None: break
                if c is None: continue
                if not c: ok=False;break
                cl2.append(c)
        if not ok: continue
        s=Cadical153(bootstrap_with=cl2)
        if s.solve():
            m=set(x for x in s.get_model() if x>0)
            rel=[(x,y) for (x,y),v in V.items() if v in m]
            print('NON-PLAIN d=%d a=%d b=%d'%(d,a,b)); print(sorted(rel)); found=True; break
    if found: break
if not found: print('all plain, d=',d)
