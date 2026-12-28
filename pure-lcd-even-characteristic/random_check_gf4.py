import itertools, random
# GF(4): elements 0,1,2,3 with 2=w,3=w^2
def add(a,b): return a^b
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def span(rows,n):
    S=set()
    for coeffs in itertools.product(range(4),repeat=len(rows)):
        v=[0]*n
        for c,r in zip(coeffs,rows):
            v=[add(v[i],MUL[c][r[i]]) for i in range(n)]
        S.add(tuple(v))
    return S
def dual(S,n):
    return {y for y in itertools.product(range(4),repeat=n) if all(eval_dot(y,c)==0 for c in S)}
def eval_dot(a,b):
    s=0
    for x,y in zip(a,b): s^=MUL[x][y]
    return s
random.seed(1); bad=0; tested=0
for trial in range(3000):
    n=random.randint(2,5); k=random.randint(1,n-1)
    rows=[tuple(random.randrange(4) for _ in range(n)) for _ in range(k)]
    S=span(rows,n)
    if len(S)!=4**k: continue
    if min(sum(1 for x in c if x) for c in S if any(c))<2: continue
    D=dual(S,n); tested+=1
    sup=lambda v: frozenset(i for i,x in enumerate(v) if x)
    supC={sup(c) for c in S if any(c)}; supD={sup(y) for y in D if any(y)}
    if not (supC & supD): bad+=1; print("BAD",rows)
print("tested",tested,"bad",bad)
