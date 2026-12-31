import sys
from itertools import combinations_with_replacement as cwr
def digs(x,b):
    r=[]
    while x: r.append(x%b); x//=b
    return r[::-1]
def mono(x,b):
    d=digs(x,b); return all(d[i]<=d[i+1] for i in range(len(d)-1))
b=int(sys.argv[1]); L=int(sys.argv[2])
best={}; worst=0
for l in range(1,L+1):
  for t in cwr(range(1,b),l):
    n=0
    for x in t: n=n*b+x
    if not mono(n*n,b): continue
    # runs
    runs=[]; i=0
    while i<l:
        j=i
        while j<l and t[j]==t[i]: j+=1
        runs.append((t[i],j-i)); i=j
    # positions: run i occupies from ell_{i+1} to ell_i
    pos=0; lows=[]
    for (d,r) in reversed(runs):
        lows.append((d,r,pos)); pos+=r
    for (d,r,below) in lows:
        good = (d*d)%(b-1)==0 and d<b-1
        if not good:
            best[d]=max(best.get(d,0),r)
            # cut inequality: ell_i = below+r <= 2*below + C
            worst=max(worst,(below+r)-2*below)
print(b,"max run of bad digits:",best,"max (ell_i-2ell_{i+1}) for bad runs:",worst)
