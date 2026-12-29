import itertools
# GF(8) with x^3+x+1
EXP=[0]*14; LOG=[0]*8; v=1
for i in range(7):
    EXP[i]=v; LOG[v]=i; v<<=1
    if v&8: v^=0b1011
for i in range(7,14): EXP[i]=EXP[i-7]
def mul(a,b): return 0 if a==0 or b==0 else EXP[LOG[a]+LOG[b]]
def inv(a): return EXP[(7-LOG[a])%7]
def pw(a,e): return EXP[(LOG[a]*e)%7]
P4=[(0,-1),(0,0),(1,0),(2,0),(3,0),(0,1)]
P5=[(-1,-1),(0,0),(1,0),(2,0),(3,0),(0,1)]
pts=[(x,y) for x in range(1,8) for y in range(1,8)]
def gen(P): return [[mul(pw(x,a),pw(y,b)) for (x,y) in pts] for (a,b) in P]
from collections import Counter
def wd(G):
    k=len(G); n=len(G[0]); c=Counter()
    for coef in itertools.product(range(8),repeat=k):
        w=0
        for j in range(n):
            s=0
            for i in range(k):
                if coef[i]: s^=mul(coef[i],G[i][j])
            w+= s!=0
        c[w]+=1
    return sorted(c.items())
G4=gen(P4); G5=gen(P5)

print(wd(G4)); print(wd(G5))
