import itertools
def analyse(rel,name):
    N=16
    le=lambda x,y: x==y or x==0 or (x,y) in rel
    R=range(N)
    ax=all(not(le(b,a) and le(c,a)) or le(b^c,a) for a in R for b in R for c in R) and all(not(le(a,b) and le(a,c)) or le(a,a^b^c) for a in R for b in R for c in R)
    po=all(not(le(a,b) and le(b,c)) or le(a,c) for a in R for b in R for c in R) and all(not(le(a,b) and le(b,a)) or a==b for a in R for b in R)
    par=lambda f,x: bin(f&x).count('1')%2
    op=[f for f in range(1,N) if all(not(par(f,x) and not par(f,y)) for x in R for y in R if le(x,y))]
    ind=[(b,c) for b in R for c in R if b and c and b!=c and le(b,b^c)]
    comp=[f for f in range(1,N) if not any(par(f,b) and par(f,c) for b,c in ind)]
    plain=all(any(par(f,a) and not par(f,b) for f in op) for a in R for b in R if not le(a,b))
    r={x:sum(par(f,x) for f in comp) for x in R}
    print(name,'poset',po,'additive',ax,'orderpres',op,'compatible',comp,'plain',plain,'rank r',[r[x] for x in R])
    if all(r[x]>0 for x in range(1,N)):
        # brute check rank conditions for |K|<=5
        ok=all(r[b^c]==r[b]+r[c] for b,c in ind)
        for k in range(1,6):
            for K in itertools.combinations(range(1,N),k):
                S=0
                for j in range(1,k+1):
                    for J in itertools.combinations(K,j):
                        s=0
                        for x in J: s^=x
                        S+=(-1)**(j+1)*r[s]
                if S<0 or S%(2**(k-1)): ok=False
        print('  rank conditions (additivity, |K|<=5):',ok)
analyse([(1, 14), (4, 12), (5, 3), (6, 3), (7, 13), (8, 12), (9, 2), (10, 13), (11, 2), (15, 14)],'P1')
analyse([(1, 8), (4, 2), (6, 2), (7, 13), (9, 8), (10, 13)],'P2')
