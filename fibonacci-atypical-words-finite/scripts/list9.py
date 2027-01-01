def fib(n):
    a,b='a','ab'
    while len(b)<n: a,b=b,b+a
    return b[:n]
F=fib(300000)
fs={}
def fac(L):
    if L not in fs: fs[L]=set(F[i:i+L] for i in range(len(F)-L))
    return fs[L]
inL=lambda w: w in fac(len(w))
M=12
imgs=[w for l in range(1,M+1) for w in sorted({x for x in fac(l)}|{x.translate(str.maketrans('ab','ba')) for x in fac(l)})]
# psi in E(f) iff maps all factors of length 25 into L (heuristic test; E(f) members found exactly = <phi,phit>)
test=sorted(fac(25))
inE={}
def isE(x,y):
    k=(x,y)
    if k not in inE: inE[k]=all(inL(''.join(x if c=='a' else y for c in w)) for w in test)
    return inE[k]
atyp={}
for n in range(1,12):
    for u in sorted(fac(n)):
        wit=[(x,y) for x in imgs for y in imgs if inL(''.join(x if c=='a' else y for c in u)) and not isE(x,y)]
        if wit: atyp[u]=wit
    print(n, sorted(u for u in atyp if len(u)==n), flush=True)
mx=[u for u in atyp if not any(u!=v and u in v for v in atyp)]
print('maximal:', sorted(mx,key=len))
for u in mx:
    if len(u)>=8: print(u, atyp[u][:6])
