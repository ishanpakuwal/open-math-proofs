import itertools, sympy as sp
n=4
P=list(itertools.permutations(range(n)))
def blocks(s): return sum(1 for k in range(1,n+1) if set(s[:k])==set(range(k)))
T=[s for s in P if blocks(s)==1]
idx={p:i for i,p in enumerate(P)}
def mul(a,b): return tuple(a[b[i]] for i in range(n))  # (ab)(i)=a(b(i))
def inv(a):
    r=[0]*n
    for i,x in enumerate(a): r[x]=i
    return tuple(r)
A=sp.zeros(24,24)
for g in P:
    for h in P:
        if mul(h,inv(g)) in T: A[idx[g],idx[h]]=1
l=1+sp.sqrt(2)
N=(A-l*sp.eye(24)).nullspace()
print(len(N))
# try ordered pair vectors: f(g)= w[g(0)][g(1)]  etc  search integer combination
for v in N[:6]:
    print([sp.nsimplify(sp.simplify(x)) for x in v])
