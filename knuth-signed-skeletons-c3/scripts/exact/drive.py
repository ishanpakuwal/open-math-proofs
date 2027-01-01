import sys,itertools,pickle
sys.path.insert(0,'.')
from exact import *
from fractions import Fraction as Fr
from math import gcd
from multiprocessing import Pool
def inv4(M):
    n=4; A=[[Fr(x) for x in r]+[Fr(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        pv=A[c][c]; A[c]=[x/pv for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [r[n:] for r in A]
def planes_for(V,inf,order):
    vi=V[inf]
    for comb in itertools.combinations(range(4),3):
        M=[[int(i==c) for i in range(4)] for c in comb]+[list(vi)]
        try: B=inv4(M); break
        except StopIteration: continue
    out=[]
    for j in order:
        w=[sum(Fr(V[j][k])*B[k][c] for k in range(4)) for c in range(4)]
        den=1
        for x in w: den=den*x.denominator//gcd(den,x.denominator)
        w=[int(x*den) for x in w]; g=0
        for x in w: g=gcd(g,abs(x))
        w=[x//g for x in w]
        out.append((tuple(w[:3]),-w[3]))
    return out
CL=[v for v in __import__('json').load(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'arrangements11.json')))]
def cases(nplanes):
    # all labelled cases: class, element at infinity, ordered choice of nplanes others
    for ci,V in enumerate(CL):
        for inf in range(7):
            rest=[j for j in range(7) if j!=inf]
            for order in itertools.permutations(rest,nplanes):
                yield ci,inf,order
def work(arg):
    systems,groupings,ci,inf,order=arg
    P=planes_for(CL[ci],inf,order)
    hits=[]
    for si,(faces,planemap,groups) in enumerate(zip(systems,*zip(*groupings))):
        pl=[P[planemap[f]] for f in range(len(faces))]
        r=embedded(faces,pl,groups)
        if r: hits.append(si)
    return (ci,inf,order,hits)
if __name__=="__main__":
    pass
