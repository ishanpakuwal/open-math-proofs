def fib(n):
    a,b='a','ab'
    while len(b)<n: a,b=b,b+a
    return b[:n]
F=fib(100000)
def ok(u,t=8):
    n=len(u)
    deep=lambda v: any(u.startswith(v,p) for p in range(t, n-t-len(v)+1))
    return deep('abab') and deep('abaaba')
for N in range(10,200):
    fs=set(F[i:i+N] for i in range(len(F)-N))
    if all(ok(u) for u in fs): print('N =',N); break
