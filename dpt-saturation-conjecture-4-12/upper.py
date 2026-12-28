import itertools
P={(0,0,0),(1,1,0),(1,0,1),(0,1,1),(1,1,1)}
M7=[(0,0,0,1,1,1,1),(0,0,1,1,1,1,0),(0,1,0,0,1,1,1),(0,1,1,0,1,1,0),(1,0,0,1,0,1,1),(1,1,0,0,0,1,1),(1,1,1,0,0,1,0)]
def cols(M): return [tuple(r[j] for r in M) for j in range(len(M[0]))]
def hasF(C,n):
    for X in itertools.combinations(range(n),3):
        if P<={tuple(c[i] for i in X) for c in C}: return True
    return False
def saturated(M):
    n=len(M); C=cols(M)
    if len(set(C))!=len(C) or hasF(C,n): return False
    trips=list(itertools.combinations(range(n),3))
    pat=[{tuple(c[i] for i in X) for c in C} for X in trips]
    need=[(X,next(iter(P-s))) for X,s in zip(trips,pat) if len(P-s)==1]
    Cs=set(C)
    for T in itertools.product((0,1),repeat=n):
        if T in Cs: continue
        if not any(tuple(T[i] for i in X)==p for X,p in need): return False
    return True
C=cols(M7)
for r in range(7):
    bad=any(sum(a!=b for a,b in zip(C[j],C[k]))==1 and C[j][r]!=C[k][r] for j in range(7) for k in range(j+1,7))
    print('row',r,'pair differing only there:',bad)
r=0
for n in range(7,13):
    M=M7+[M7[r]]*(n-7); print(n, saturated(M))
