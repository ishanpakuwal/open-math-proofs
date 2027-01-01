import sys
def fib(n):
    a,b='a','ab'
    while len(b)<n: a,b=b,b+a
    return b[:n]
F=fib(400000)
def swap(w): return w.translate(str.maketrans('ab','ba'))
fs={}
def factors(L):
    if L not in fs: fs[L]=set(F[i:i+L] for i in range(len(F)-L))
    return fs[L]
def inL(w): return w in factors(len(w))
def inLbar(w): return inL(w) or inL(swap(w))
Lmax=int(sys.argv[1]); umin=int(sys.argv[2]); umax=int(sys.argv[3])
imgs=sorted(set().union(*[factors(l)|set(swap(x) for x in factors(l)) for l in range(1,Lmax+1)]),key=len)
testw=sorted(factors(12))+sorted(factors(25))
res={}
for n in range(umin,umax+1):
    us=sorted(factors(n))
    for u in us:
        for x in imgs:
            for y in imgs:
                img=''.join(x if c=='a' else y for c in u)
                if not inL(img): continue
                psi={'a':x,'b':y}
                if any(not inLbar(''.join(psi[c] for c in w)) for w in testw):
                    res.setdefault(n,set()).add(u); print('atypical',n,u,x,y,flush=True); break
            else: continue
            break
print({n:len(v) for n,v in res.items()})
