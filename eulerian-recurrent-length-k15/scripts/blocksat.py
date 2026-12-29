import sys, itertools, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
n,L,r=map(int,sys.argv[1:4]); solver=sys.argv[4] if len(sys.argv)>4 else 'cd19'
N=n*(n-1)//2; B=N//r; assert N%r==0
sig=list(range(n)); c=n//r
for q in range(c):
    for t in range(r): sig[q*r+t]=q*r+(t+1)%r
def pw(k,v):
    for _ in range(k): v=sig[v]
    return v
oid={}; keys={}
for u in range(n):
    for v in range(n):
        if u!=v:
            key=min(tuple(sorted((pw(k,u),pw(k,v)))) for k in range(r))
            oid[u,v]=keys.setdefault(key,len(keys))
assert len(keys)==B,(len(keys),B)
P=IDPool(); X=lambda i,v:P.id(('x',i,v)); T=lambda i,o:P.id(('t',i,o))
cl=[]
for i in range(B):
    cl+=CardEnc.equals([X(i,v) for v in range(n)],1,vpool=P,encoding=EncType.seqcounter).clauses
cl.append([X(0,0)])
# transitions: i -> i+1 for i<B-1, and B-1 -> sigma(b0)
def nxt(i,v): return (i+1,v) if i<B-1 else None
for i in range(B):
    for u in range(n):
        for v in range(n):
            if u==v: continue
            if i<B-1: cl.append([-X(i,u),-X(i+1,v),T(i,oid[u,v])])
            else:
                # b[B-1]=u, next = sigma(b0); b0=w with sigma(w)=v
                w=sig.index(v); cl.append([-X(i,u),-X(0,w),T(i,oid[u,v])])
    if i==B-1:
        for u in range(n): cl.append([-X(i,u),-X(0,sig.index(u))])
for o in range(B):
    cl+=CardEnc.atmost([T(i,o) for i in range(B)],1,vpool=P,encoding=EncType.seqcounter).clauses
for i in range(B):
    cl+=CardEnc.atmost([T(i,o) for o in range(B)],1,vpool=P,encoding=EncType.seqcounter).clauses
# gaps within block
for i in range(B):
    for j in range(i+1,min(B,i+L)):
        for v in range(n): cl.append([-X(i,v),-X(j,v)])
# across: s[kB+i]=sigma^k b_i, s[(k+1)B+j]=sigma^{k+1} b_j; equal iff b_i=sigma(b_j); distance B+j-i
for d in range(1,(L-1)//B+2):
    for i in range(B):
        for j in range(B):
            if d*B+j-i<L:
                for w in range(n): cl.append([-X(i,pw(d,w)),-X(j,w)])
t=time.time()
with Solver(name=solver,bootstrap_with=cl) as s:
    ok=s.solve(); print('n',n,'L',L,'r',r,'B',B,'sat',ok,'time',round(time.time()-t,1),flush=True)
    if ok:
        m=set(l for l in s.get_model() if l>0)
        b=[next(v for v in range(n) if X(i,v) in m) for i in range(B)]
        seq=[pw(k,x) for k in range(r) for x in b]
        print('FOUND:',' '.join(map(str,seq)))
