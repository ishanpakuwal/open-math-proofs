import itertools
def vortex(a,b,c,d): # cyclic order around square: a(tl) b(tr) c(br) d(bl)
    v=[a,b,c,d]; k=v.index(min(v)); w=v[k:]+v[:k]
    return (w[1]<w[2]<w[3]) or (w[3]<w[2]<w[1])
def whirl(M,m,n):
    return all(vortex(M[i][j],M[i][j+1],M[i+1][j+1],M[i+1][j]) for i in range(m-1) for j in range(n-1))
for (m,n) in [(2,2),(2,3),(3,3)]:
    c=0
    for p in itertools.permutations(range(m*n)):
        M=[p[i*n:(i+1)*n] for i in range(m)]
        c+=whirl(M,m,n)
    print(m,n,c)
