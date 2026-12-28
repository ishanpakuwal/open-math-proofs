import itertools,random,sys
from fractions import Fraction as F
sys.setrecursionlimit(10000)
exec(open('check_ties.py').read().split('n=int(sys.argv[1])')[0])
random.seed(1)
for n in range(4,11):
    mn=None
    for trial in range(30 if n>6 else 1000):
        taxa=list(range(1,n+1)); random.shuffle(taxa)
        # random tree by random stepwise addition
        T=[(taxa[0],'u0'),(taxa[1],'u0'),(taxa[2],'u0')]
        for k,x in enumerate(taxa[3:],1):
            idx=random.randrange(len(T)); a,b=T[idx]; u='u%d'%k
            T=T[:idx]+T[idx+1:]+[(a,u),(u,b),(x,u)]
        L=sorted(taxa); P=paths(T,L); S=splits(T,L)
        for r in range(1,n//2+1):
            for X in itertools.combinations(L,r):
                Xs=frozenset(X); Y=[j for j in L if j not in Xs]
                g=sum(F(2)**(1-len(P[(i,j)])) for i in X for j in Y)
                issplit = r==1 or min(Xs,frozenset(Y),key=lambda z:sorted(z)) in S
                if g<1 or (g==1)!=issplit: print('FAIL',n,T,X,g,issplit); sys.exit()
                if not issplit: mn=g if mn is None else min(mn,g)
    print(n,'ok, min non-split g',mn)
