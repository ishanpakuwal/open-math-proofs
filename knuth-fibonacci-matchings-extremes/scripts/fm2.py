import itertools,sys
from fractions import Fraction
def size(p,n):
    tot=1; level={frozenset():1}
    for v in p:
        nxt={}
        for used,c in level.items():
            for w in (v-1,v,v+1):
                if 1<=w<=n and w not in used:
                    u=used|{w}; nxt[u]=nxt.get(u,0)+c
        tot+=sum(nxt.values()); level=nxt
    return tot
for n in range(1,int(sys.argv[1])+1):
    best=None;worst=None;S=0;cnt=0;argmin=[];argmax=[]
    for p in itertools.permutations(range(1,n+1)):
        s=size(p,n); S+=s; cnt+=1
        if best is None or s<best: best=s; argmin=[p]
        elif s==best: argmin.append(p)
        if worst is None or s>worst: worst=s; argmax=[p]
        elif s==worst: argmax.append(p)
    print(n,size(tuple(range(1,n+1)),n),best,len(argmin),argmin[:4],worst,len(argmax),argmax[:4],Fraction(S,cnt),flush=True)
