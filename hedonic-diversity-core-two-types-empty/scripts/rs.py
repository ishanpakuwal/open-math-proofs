import random,sys,itertools
from fractions import Fraction as F
from core2 import make
from core import sp_order
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); T=int(sys.argv[3])
cache={}
cnt=0
for tr in range(T):
    while True:
        tot=[random.randint(0,N) for _ in range(4)]
        if 3<=sum(tot)<=N and tot[0]+tot[2]>0 and tot[1]+tot[3]>0 and (tot[0]+tot[1])>0 and (tot[2]+tot[3])>0: break
    n=sum(tot); R=tot[0]+tot[2]
    thetas=sorted(set(F(r,s) for s in range(1,n+1) for r in range(0,min(R,s)+1) if s-r<=n-R))
    key=tuple(tot)
    if key not in cache: cache[key]=make([(0,1,tot[0]),(0,0,tot[1]),(1,1,tot[2]),(1,0,tot[3])])
    core,coal,rat=cache[key]
    rank=[]
    for c in range(2):
        mixed=[t for t in thetas if 0<t<1]
        o=sp_order(thetas, random.choice(mixed)); rank.append({t:i for i,t in enumerate(o)})
    P=core(rank); cnt+=1
    if P is None:
        print("EMPTY",tot,[[str(t) for t in sorted(rank[c],key=rank[c].get)] for c in range(2)]); sys.stdout.flush()
print("done",cnt)
