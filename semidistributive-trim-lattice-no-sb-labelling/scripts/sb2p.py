import itertools
E=[frozenset(s) for s in [(),(0,),(4,),(1,4),(2,4),(3,4),(1,2,4),(1,3,4),(2,3,4),(1,2,3,4),(0,1,2,3,4)]]
n=11; R=range(n)
le=lambda i,j:E[i]<=E[j]
def join(i,j):
    ub=[k for k in R if le(i,k) and le(j,k)]; return [k for k in ub if all(le(k,l) for l in ub)][0]
cov=lambda i,j:i!=j and le(i,j) and not any(k not in(i,j) and le(i,k) and le(k,j) for k in R)
lab={}
for x in R:
    for y in R:
        if cov(x,y):
            if x==0: lab[(x,y)]='A' if y==1 else 'B'
            elif x==1: lab[(x,y)]='B'
            elif x==9: lab[(x,y)]='A'
            else: lab[(x,y)]=min(E[y]-E[x])
def chains(a,b):
    if a==b: yield []; return
    for c in R:
        if cov(a,c) and le(c,b):
            for ch in chains(c,b): yield [lab[(a,c)]]+ch
ok=True
for x in R:
    at=[y for y in R if cov(x,y)]
    if len({lab[(x,y)] for y in at})<len(at): ok=False; print('SB1',x)
    for r in range(1,len(at)+1):
        for B in itertools.combinations(at,r):
            b=B[0]
            for y in B[1:]: b=join(b,y)
            want={lab[(x,y)] for y in B}; bad={lab[(x,z)] for z in at if z not in B}
            for ch in chains(x,b):
                if not want<=set(ch) or set(ch)&bad: ok=False; print('SB2p',x,B,ch)
print('SB1+SB2prime ok:',ok)
