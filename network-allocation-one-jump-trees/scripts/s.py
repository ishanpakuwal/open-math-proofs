import sys, itertools
from pysat.solvers import Cadical153
def g6(l):
    n=ord(l[0])-63; bits=[]
    for ch in l[1:]:
        v=ord(ch)-63; bits+= [(v>>(5-i))&1 for i in range(6)]
    adj=[set() for _ in range(n)]; t=0
    for j in range(1,n):
        for i in range(j):
            if bits[t]: adj[i].add(j); adj[j].add(i)
            t+=1
    return n,adj
import os
SP=os.environ.get('SP')=='1'
IDENT=os.environ.get('ID')=='1'
def solve(n,adj,k):
    D=max(len(a) for a in adj)
    vid={}
    def X(i,a,b):
        if a<b: return vid.setdefault((i,a,b),len(vid)+1)
        return -X(i,b,a)
    s=Cadical153()
    for i in range(k):
        for a,b,c in itertools.permutations(range(D+1),3):
            s.add_clause([-X(i,a,b),-X(i,b,c),X(i,a,c)])
        if SP:
            for a,b,c in itertools.combinations(range(D+1),3):
                s.add_clause([-X(i,a,b),X(i,b,c)])
        if IDENT and i>0:
            for a,b in itertools.combinations(range(D+1),2):
                s.add_clause([-X(i,a,b),X(0,a,b)]); s.add_clause([X(i,a,b),-X(0,a,b)])
    for pos in itertools.permutations(range(n),k):
        occ=set(pos); cl=set()
        for i,v in enumerate(pos):
            a=len(adj[v]&occ)
            for z in adj[v]:
                if z in occ: continue
                b=len((adj[z]&occ)-{v})
                if b!=a: cl.add(X(i,b,a))
        cl=list(cl)
        if not cl: return None
        s.add_clause(cl)
    if s.solve():
        m=set(x for x in s.get_model() if x>0)
        return {key:(v in m) for key,v in vid.items()}
    return None
if __name__=="__main__":
 for l in sys.stdin:
     l=l.strip(); n,adj=g6(l)
     for k in range(2,n):
         r=solve(n,adj,k)
         if r is not None: print("NOSTABLE",l,k,r); sys.stdout.flush()
 print("done",file=sys.stderr)
 