import sys
from itertools import combinations_with_replacement as cwr
def digs(x,b):
    r=[]
    while x: r.append(x%b); x//=b
    return r[::-1]
def mono(x,b):
    d=digs(x,b); return all(d[i]<=d[i+1] for i in range(len(d)-1))
def run(b,L):
    cnt={}
    for l in range(1,L+1):
        c=0
        for t in cwr(range(1,b),l):
            n=0
            for x in t: n=n*b+x
            if mono(n*n,b): c+=1
        cnt[l]=c
    return cnt
for b in range(2,int(sys.argv[1])+1):
    L=int(sys.argv[2]) if b<8 else int(sys.argv[3])
    c=run(b,L)
    sf=all((b-1)%(p*p) for p in range(2,b))
    print(b, 'squarefree' if sf else 'nonsf', [c[l] for l in sorted(c)], flush=True)
