def per(F,n):
    F=sorted(F); dp={0:1}
    for (l,r) in F:
        nd={}
        for m,c in dp.items():
            for v in range(l,r+1):
                if not m>>v&1: nd[m|1<<v]=nd.get(m|1<<v,0)+c
        dp=nd
    return sum(dp.values())
def B(n,k): a,b=n-k,k; return [(i,i+b) for i in range(1,a+1)]+[(t,t+a) for t in range(1,b+1)]
def Fam(n,k):
    a,b=n-k,k
    return [(1,1+b)]+[(t,t+b+1) for t in range(1,b+1)]+[(t+1,t+a) for t in range(1,b+1)]+[(i,i+b) for i in range(b+2,a+1)]
for n in range(3,14):
    for k in range(1,n):
        if n-k>=k+2:
            x,y,z=per(B(n,k),n),per(Fam(n,k),n),per(B(n,k+1),n)
            assert x<=y<=z,(n,k,x,y,z)
            print(n,k,x,y,z, 'strict' if x<z else 'EQ')
    if n%2:
        m=n//2
        S=[(i,i+m+1) for i in range(1,m+1)]+[(m+1,m+1)]+[(t,t+m+1) for t in range(1,m+1)]
        print(n,'sigma',per(S,n),per(B(n,m),n))
