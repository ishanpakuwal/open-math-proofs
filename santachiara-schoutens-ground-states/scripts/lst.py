# Exact mirror of the Lean definitions (list of (hole position, charge of cluster after it))
import itertools, sys
from math import comb
def size(L,s,r):
    nxt = s[r+1][0] if r+1<len(s) else s[0][0]+L
    return nxt - s[r][0] - 1
def amp1(s1,q1,s2,q2): return 1 if -1<=q1+q2+1<=1 else 0
def qterms(L,s,amp):
    out=[]
    if len(s)<2: return out
    for r in range(len(s)):
        p = r-1 if r>=1 else len(s)-1
        a = amp(size(L,s,p),s[p][1],size(L,s,r),s[r][1])
        c = (-1)**(s[r][0]-r) * a
        t = list(s); hp,qp=t[p]; t[p]=(hp,qp+s[r][1]+1); del t[r]
        out.append((c,tuple(t)))
    return out
def valid(L,s):
    if not s: return False
    ps=[h for h,_ in s]
    if any(b<=a for a,b in zip(ps,ps[1:])) or ps[-1]>=L: return False
    for r,(h,q) in enumerate(s):
        if q not in (-1,0,1) or (size(L,s,r)-q)%2: return False
    return True
def states(L,h):
    for ps in itertools.combinations(range(L),h):
        for qs in itertools.product((-1,0,1),repeat=h):
            s=tuple(zip(ps,qs))
            if valid(L,s): yield s
def Phi(L,t):
    if len(t)!=2: return 0
    (i,qi),(j,qj)=t
    if qi+qj!=0: return 0
    d=j-i
    return {0:L-2*d,-1:2*d,1:-2*(L-d)}[qi]
def psi(L):
    v={((i,0),(i+1,0)):-1 for i in range(L-1)}
    v[((0,0),(L-1,0))]=1
    return v
def check(L):
    badA=0
    for s in states(L,3):
        tot=sum(c*Phi(L,t) for c,t in qterms(L,s,amp1))
        if tot: badA+=1
    out={}
    for s,v in psi(L).items():
        assert valid(L,s)
        for c,t in qterms(L,s,amp1): out[t]=out.get(t,0)+c*v
    pair=sum(v*Phi(L,s) for s,v in psi(L).items())
    return badA, sum(1 for x in out.values() if x), pair
if __name__=='__main__':
    for L in range(4,int(sys.argv[1])+1,2): print(L,check(L),flush=True)
