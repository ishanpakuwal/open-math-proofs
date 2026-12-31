import sys, itertools
from functools import lru_cache
m=int(sys.argv[1]); n=int(sys.argv[2])
def hseqs(L, lowfn, top):
    # nondecreasing sequences length L, h_j>=lowfn(j), <=top, last == top
    res=[]
    def rec(j,prev,cur):
        if j>L:
            if cur[-1]==top: res.append(tuple(cur))
            return
        for v in range(max(prev,lowfn(j)),top+1):
            cur.append(v); rec(j+1,v,cur); cur.pop()
    rec(1,0,[]); return res
def word(h,top,mult=1):
    # h heights of east steps; build N/E word, each N repeated mult times
    w=[];cur=0
    for x in h:
        while cur<x: w+= ['N']*mult; cur+=1
        w.append('E')
    return w
def bracket(w):
    # for each N, number of N's in the excursion from that N to its matching E
    res=[]; 
    for i,c in enumerate(w):
        if c!='N': continue
        d=0;cnt=0
        for c2 in w[i:]:
            if c2=='N': d+=1; cnt+=1
            else:
                d-=1
                if d==0: break
        res.append(cnt)
    return tuple(res)
Dn=hseqs(n,lambda j:j,n)
br={q:bracket(word(q,n)) for q in Dn}
def leq(p,q): return all(a<=b for a,b in zip(br[p],br[q]))
# meet/join in Tamari via brackets: compute by brute force over Dn
def meet(p,q):
    lows=[r for r in Dn if leq(r,p) and leq(r,q)]
    best=[r for r in lows if all(leq(s,r) for s in lows)]; assert len(best)==1; return best[0]
def join(p,q):
    ups=[r for r in Dn if leq(p,r) and leq(q,r)]
    best=[r for r in ups if all(leq(r,s) for s in ups)]; assert len(best)==1; return best[0]
meet=lru_cache(None)(meet); join=lru_cache(None)(join)
Dm=hseqs(m*n,lambda j:-(-j//m),n)
brm={p:bracket(word(p,n,m)) for p in Dm}
def leqm(p,q): return all(a<=b for a,b in zip(brm[p],brm[q]))
def zeta(p):
    qs=[tuple(p[i::m]) for i in range(m)]
    for i in range(m):
        for j in range(i+1,m):
            a,b=qs[i],qs[j]; qs[i]=meet(a,b); qs[j]=join(a,b)
    return tuple(qs)
Z={p:zeta(p) for p in Dm}
print("m",m,"n",n,"|Dm|",len(Dm),"injective",len(set(Z.values()))==len(Dm))
def leqc(x,y): return all(leq(a,b) for a,b in zip(x,y))
bad=0
for p in Dm:
    for q in Dm:
        if leqm(p,q)!=leqc(Z[p],Z[q]): bad+=1
print("zeta order-isomorphism failures:",bad)
import collections
cand={}
def test(f):
    for p in Dm:
        b=brm[p]; zs=Z[p]
        for i in range(m):
            for k in range(n):
                block=b[k*m:(k+1)*m]
                if br[zs[i]][k]!=f(block,i,k): return False
    return True
fs={
 'ceil(b[m-1-i]/m)': lambda bl,i,k: -(-bl[m-1-i]//m),
 'floor(b[m-1-i]/m)': lambda bl,i,k: bl[m-1-i]//m,
 'ceil(b[i]/m)': lambda bl,i,k: -(-bl[i]//m),
 'ceil((b[m-1-i]+i)/m)?': lambda bl,i,k: -(-(bl[m-1-i])//m),
 'floor((b[0]+ i)/m)': lambda bl,i,k: (bl[0]+i)//m,
 'ceil((b[0]-i)/m)': lambda bl,i,k: -(-(bl[0]-i)//m),
 'floor((b[0]-1+i+1)/m)':lambda bl,i,k:(bl[0]+i)//m,
}
for name,f in fs.items(): print(name,test(f))
p=Dm[len(Dm)//2]; print(p, brm[p], [br[z] for z in Z[p]])
def cmin(x,y): return tuple(min(a,b) for a,b in zip(x,y))
def cmax(x,y): return tuple(max(a,b) for a,b in zip(x,y))
ms_ok=True; cw_ok=True; meet_ok=True
for p in Dm:
    b=brm[p]; qs=[tuple(p[i::m]) for i in range(m)]
    for k in range(n):
        if sorted(br[q][k] for q in qs)!=sorted(-(-b[k*m+j]//m) for j in range(m)): ms_ok=False
    for i in range(m):
        for j in range(i+1,m):
            a,c=qs[i],qs[j]; mt,jn=meet(a,c),join(a,c)
            if br[mt]!=cmin(br[a],br[c]): meet_ok=False
            if br[jn]!=cmax(br[a],br[c]): cw_ok=False
            qs[i],qs[j]=mt,jn
# global meet test
gm=all(br[meet(a,c)]==cmin(br[a],br[c]) for a in Dn for c in Dn)
print("multiset per coord:",ms_ok,"meet=min in bouncing:",meet_ok,"join=max in bouncing:",cw_ok,"meet=min globally:",gm)
import random
random.seed(1)
for p in random.sample(Dm,4):
    b=brm[p]; qs=[tuple(p[i::m]) for i in range(m)]
    print("p",p,"blocks",[b[k*m:(k+1)*m] for k in range(n)])
    print("   strips br",[br[q] for q in qs])
