def fib(n):
    a,b='a','ab'
    while len(b)<n: a,b=b,b+a
    return b[:n]
F=fib(300000)
def swap(w): return w.translate(str.maketrans('ab','ba'))
fs={}
def inL(w):
    L=len(w)
    if L not in fs: fs[L]=set(F[i:i+L] for i in range(len(F)-L))
    return w in fs[L]
inLbar=lambda w: inL(w) or inL(swap(w))
phi={'a':'ab','b':'a'}
ws=set(F[i:i+12] for i in range(2000))
for w in sorted(ws):
    im=''.join(phi[c] for c in swap(w))
    if not inLbar(im): print('phi(xi w) not in Lbar:', swap(w), '->', im); break
