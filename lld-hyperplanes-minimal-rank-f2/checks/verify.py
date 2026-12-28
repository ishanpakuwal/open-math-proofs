import itertools, sys, ast
def rank(M):
    M=[r[:] for r in M]; rk=0; rows=len(M); cols=len(M[0])
    for c in range(cols):
        p=next((i for i in range(rk,rows) if M[i][c]),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for i in range(rows):
            if i!=rk and M[i][c]: M[i]=[a^b for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
def add(X,Y): return [[a^b for a,b in zip(r,s)] for r,s in zip(X,Y)]
def comb(Ms,c):
    Z=[[0]*len(Ms[0][0]) for _ in Ms[0]]
    for k,ck in enumerate(c):
        if ck: Z=add(Z,Ms[k])
    return Z
def apply(M,x): return tuple(sum(a*b for a,b in zip(r,x))%2 for r in M)
lines=open(sys.argv[1]).read().split('\n')
Ms=[ast.literal_eval(l.split(' ',1)[1]) for l in lines if l.startswith('A')]
B=[ast.literal_eval(l.split(' ',1)[1]) for l in lines if l.startswith('B')][0]
n=len(Ms); m=len(B); d=len(B[0])
S=Ms+[B]
# dim S = n+1
assert all(any(any(r) for r in comb(S,c)) for c in itertools.product((0,1),repeat=n+1) if any(c)), "S not n+1 dim"
mrkT=min(rank(comb(Ms,c)) for c in itertools.product((0,1),repeat=n) if any(c))
lld=all(any(not any(apply(comb(S,c),x)) for c in itertools.product((0,1),repeat=n+1) if any(c)) for x in itertools.product((0,1),repeat=d))
refl=all(any(apply(B,x)==apply(comb(Ms,c),x) for c in itertools.product((0,1),repeat=n)) for x in itertools.product((0,1),repeat=d))
print('n',n,'U dim',d,'V dim',m,'dim S',n+1,'S LLD',lld,'mrk T',mrkT,'2n-2',2*n-2,'B in R(T)',refl)
