from itertools import combinations_with_replacement as cwr
import sys
def digs(x,b):
    r=[]
    while x: r.append(x%b); x//=b
    return r[::-1]
def mono(x,b):
    d=digs(x,b); return all(d[i]<=d[i+1] for i in range(len(d)-1))
for b in map(int,sys.argv[2:]):
    L=int(sys.argv[1])
    out=[]
    for t in cwr(range(1,b),L):
        n=0
        for x in t: n=n*b+x
        if mono(n*n,b): out.append(''.join('0123456789abcdefghij'[x] for x in t))
    print(b,out)
