# search pairs X=a..a, Y=b..b (|X|+|Y|>=3) with psi(v) in L for all v in L of length<=K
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
import sys
K=int(sys.argv[1]); M=int(sys.argv[2])
V=[v for l in range(2,K+1) for v in fac(l)]
cnt=0
for lx in range(1,M+1):
  for X in fac(lx):
    if X[0]!='a' or X[-1]!='a': continue
    for ly in range(1,M+1):
      if lx+ly<3: continue
      for Y in fac(ly):
        if Y[0]!='b' or Y[-1]!='b': continue
        p={'a':X,'b':Y}
        if all(inL(''.join(p[c] for c in v)) for v in V): print('survivor',X,Y); cnt+=1
print('survivors',cnt)
