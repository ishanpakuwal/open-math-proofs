import random,sys
from fractions import Fraction as F
from core2 import make
from core import sp_order
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); T=int(sys.argv[3])
cache={}; st={'n':0,'oneratio':0,'oneratio_le1mono_each':0}
fails=[]
for tr in range(T):
    R=random.randint(1,N-1); B=random.randint(1,N-R); n=R+B
    th=sorted(set(F(r,s) for s in range(1,n+1) for r in range(0,min(R,s)+1) if s-r<=B))
    if (R,B) not in cache: cache[(R,B)]=make([(0,1,R),(1,0,B)])
    core,coal,rat=cache[(R,B)]
    rk=[{t:i for i,t in enumerate(sp_order(th,random.choice(th)))} for c in range(2)]
    Ps=core(rk,find_all=True); st['n']+=1
    assert Ps
    def mixed_ratios(P): return set(rat[v] for v in P if v[0]>0 and v[1]>0)
    good=[P for P in Ps if len(mixed_ratios(P))<=1]
    if good: st['oneratio']+=1
    elif len(fails)<4: fails.append((R,B,[str(t) for t in sorted(rk[0],key=rk[0].get)][:8],[str(t) for t in sorted(rk[1],key=rk[1].get)][:8],Ps[:2]))
print(st)
for f in fails: print(f)
