def fib(n):
    a,b='a','ab'
    while len(b)<n: a,b=b,b+a
    return b[:n]
F=fib(100000)
def ok(u,t=7):
    n=len(u)
    def deep(v):
        return any(u.startswith(v,p) for p in range(t, n-t-len(v)+1))
    return deep('abab') and deep('abaaba') and deep(u[:t+1]) and deep(u[-(t+1):])
for N in range(20,200):
    fs=set(F[i:i+N] for i in range(len(F)-N))
    if all(ok(u) for u in fs): print('N =',N); break
