import random,sys
from fractions import Fraction as F
from core import sp_order
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); T=int(sys.argv[3])
bad=0
for tr in range(T):
    R=random.randint(1,N-1); B=random.randint(1,N-R)
    n=R+B
    th=sorted(set(F(r,s) for s in range(1,n+1) for r in range(0,min(R,s)+1) if s-r<=B))
    rk=[{t:i for i,t in enumerate(sp_order(th,random.choice(th)))} for c in range(2)]
    # sub-instances (r,b)
    for r in range(R+1):
        for b in range(B+1):
            if r+b==0: continue
            coal=[(x,y) for x in range(r+1) for y in range(b+1) if x+y>0]
            rat=lambda v: F(v[0],v[0]+v[1])
            bestR=min((rk[0][rat(v)] for v in coal if v[0]>0),default=None)
            bestB=min((rk[1][rat(v)] for v in coal if v[1]>0),default=None)
            ok=any((v[0]==0 or rk[0][rat(v)]==bestR) and (v[1]==0 or rk[1][rat(v)]==bestB) for v in coal)
            if not ok:
                bad+=1
                if bad<=3: print("NO TOP",R,B,(r,b),[str(t) for t in sorted(rk[0],key=rk[0].get)][:6],[str(t) for t in sorted(rk[1],key=rk[1].get)][:6])
                break
        else: continue
        break
print("bad",bad,"of",T)
