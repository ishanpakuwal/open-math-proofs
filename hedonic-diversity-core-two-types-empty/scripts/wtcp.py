import random,sys
from fractions import Fraction as F
from core import sp_order
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); T=int(sys.argv[3])
rat=lambda x,y: F(x,x+y)
def weak_top(r,b,rk):
    # returns T=(tr,tb) and layering, or None
    for tr in range(r+1):
        for tb in range(b+1):
            if tr+tb==0: continue
            th=rat(tr,tb)
            # red ok as first layer: for all X in S containing a red: not X > T
            redtop = tr==0 or all(rk[0][rat(x,y)]>=rk[0][th] for x in range(1,r+1) for y in range(b+1))
            bluetop= tb==0 or all(rk[1][rat(x,y)]>=rk[1][th] for x in range(r+1) for y in range(1,b+1))
            if redtop and bluetop: return (tr,tb,'single')
            # reds first, then blues: blue in X preferring X must use a red of T: X reds <= r-tr impossible
            if redtop and tb>0:
                if all(rk[1][rat(x,y)]>=rk[1][th] for x in range(0,r-tr+1) for y in range(1,b+1)): return (tr,tb,'R then B')
            if bluetop and tr>0:
                if all(rk[0][rat(x,y)]>=rk[0][th] for x in range(1,r+1) for y in range(0,b-tb+1)): return (tr,tb,'B then R')
    return None
bad=0
for tr_ in range(T):
    R=random.randint(1,N-1); B=random.randint(1,N-R); n=R+B
    th=sorted(set(F(r,s) for s in range(1,n+1) for r in range(0,min(R,s)+1) if s-r<=B))
    rk=[{t:i for i,t in enumerate(sp_order(th,random.choice(th)))} for c in range(2)]
    for r in range(R+1):
        done=False
        for b in range(B+1):
            if r+b==0: continue
            if weak_top(r,b,rk) is None:
                bad+=1; done=True
                if bad<=3: print("NO WEAK TOP",R,B,(r,b),[str(t) for t in sorted(rk[0],key=rk[0].get)][:8],[str(t) for t in sorted(rk[1],key=rk[1].get)][:8])
                break
        if done: break
print("bad",bad,"of",T)
