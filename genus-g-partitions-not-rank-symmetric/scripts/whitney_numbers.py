import sys
from collections import Counter
def setparts(n):
    def rec(i,blocks):
        if i==n: yield [b[:] for b in blocks]; return
        for b in blocks:
            b.append(i); yield from rec(i+1,blocks); b.pop()
        blocks.append([i]); yield from rec(i+1,blocks); blocks.pop()
    yield from rec(0,[])
def cycles(perm):
    n=len(perm); seen=[0]*n; c=0
    for i in range(n):
        if not seen[i]:
            c+=1; j=i
            while not seen[j]: seen[j]=1; j=perm[j]
    return c
for n in range(int(sys.argv[1]),int(sys.argv[2])):
    W=Counter()
    for P in setparts(n):
        pi=[0]*n
        for b in P:
            for t in range(len(b)): pi[b[t]]=b[(t+1)%len(b)]
        inv=[0]*n
        for i in range(n): inv[pi[i]]=i
        # pi^{-1} zeta
        z=[(i+1)%n for i in range(n)]
        comp=[inv[z[i]] for i in range(n)]
        k=len(P); g2=n+1-k-cycles(comp)
        W[(g2//2,k)]+=1
    for g in range(0,4):
        row=[W[(g,k)] for k in range(1,n+1)]
        if any(row): print(n,'g=%d'%g,row)
