from fractions import Fraction as F
def u_(n):
    s=[1]
    while len(s)<n:
        t=[]
        for c in s: t+= [1,0,0] if c else [1]
        s=t
    return s[:n]
def phir(r):
    s=[1]
    for _ in range(r):
        t=[]
        for c in s: t+= [1,0,0] if c else [1]
        s=t
    return s
U=u_(3000)
for b in ['11/10','101/100','1001/1000','10001/10000']:
    beta=F(b); x=F(1); d=[]
    for k in range(1500):
        dig=1 if beta*x>=1 else 0
        d.append(dig); x=dig+1-beta*x
    agree=next((i for i in range(1500) if d[i]!=U[i]),1500)
    # largest r with phi^r(1) prefix of d
    r=0
    while True:
        p=phir(r+1)
        if len(p)>1500 or d[:len(p)]!=p: break
        r+=1
    print(b,'agree with u:',agree,' phi^r(1) prefix up to r =',r,'len',len(phir(r)))
