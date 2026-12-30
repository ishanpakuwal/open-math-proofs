import sys
from pysat.solvers import Cadical153
exec(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'s.py')).read().split('par=lambda')[0].replace('d=int(sys.argv[1])','d=int(sys.argv[1])'))
par=lambda f,x: bin(f&x).count('1')%2
base=list(cl); top=[len(V)]
def nv(): top[0]+=1; return top[0]
comp={}
for f in range(1,N):
    v=nv(); comp[f]=v
    for b in range(1,N):
        for c in range(1,N):
            if b!=c and par(f,b) and par(f,c):
                l=lit(b,b^c,True)
                if l is True: continue
                if l is False: base.append([-v])
                else: base.append([-v,l])
for x in range(1,N): base.append([comp[f] for f in range(1,N) if par(f,x)])
found=False
for a in range(1,N):
    for b in range(N):
        if a==b: continue
        nb=lit(a,b,True)
        if nb is False: continue
        cl2=list(base)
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
            print('RANK BUT NOT PLAIN d=%d a=%d b=%d'%(d,a,b), sorted((x,y) for (x,y),v in V.items() if v in m)); found=True;break
    if found: break
if not found: print('none, d=',d)
