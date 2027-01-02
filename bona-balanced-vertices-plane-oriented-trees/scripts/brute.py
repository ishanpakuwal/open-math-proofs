# brute force increasing plane trees (PORTs): vertex i attaches to any of the 2i-3 "gaps"
from fractions import Fraction as Fr
import sys
N=int(sys.argv[1])
def rec(children, n, N, acc):
    if n==N:
        acc.append([list(c) for c in children]); return
    # new vertex n attaches to parent v at position j in 0..len(children[v])
    for v in range(n):
        for j in range(len(children[v])+1):
            children[v].insert(j,n); children.append([])
            rec(children,n+1,N,acc)
            children.pop(); children[v].pop(j)
for n in range(1,N+1):
    acc=[]; rec([[]],1,n,acc)
    bal=0; tot=0
    for ch in acc:
        rank={}
        for v in range(n-1,-1,-1):
            if not ch[v]: rank[v]=0
            else:
                rs={rank[c] for c in ch[v]}
                rank[v]= (rs.pop()+1) if (len(rs)==1 and None not in rs) else None
        bal+=sum(1 for v in range(n) if rank[v] is not None); tot+=n
    print(n,len(acc),Fr(bal,tot),float(Fr(bal,tot)))
