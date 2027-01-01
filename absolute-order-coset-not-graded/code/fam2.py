def cycles(p):
    n=len(p); seen=[0]*n; c=0
    for i in range(n):
        if not seen[i]:
            c+=1; j=i
            while not seen[j]: seen[j]=1; j=p[j]
    return c
def L(p): return len(p)-cycles(p)
def crank(w):  # coset wH, H=<i->i+1>: elements i -> w(i+k)
    n=len(w); return min(L(tuple(w[(i+k)%n] for i in range(n))) for k in range(n))
for n in range(5,26,2):
    D=tuple((-i)%n for i in range(n)); rD=crank(D)
    mx=max(crank(tuple(j if x==i else i if x==j else x for x in D)) for i in range(n) for j in range(i+1,n))
    w2=tuple((2*i)%n for i in range(n))
    print(n,'rank D',rD,'(n-1)/2',(n-1)//2,'max rank of tD',mx,'rank x2-coset',crank(w2),'>= (n+1)/2',crank(w2)>=(n+1)//2)
