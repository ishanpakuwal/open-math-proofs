def fib(n):
    a,b='a','ab'
    while len(b)<n: a,b=b,b+a
    return b[:n]
F=fib(200000)
fw=['a','ab']
while len(fw[-1])<200: fw.append(fw[-1]+fw[-2])
fac=lambda L:set(F[i:i+L] for i in range(len(F)-L))
rot=lambda w:{w[i:]+w[:i] for i in range(len(w))}
# squares
bad=0
for L in range(1,90):
    S=fac(2*L)
    roots={s[:L] for s in S if s[:L]==s[L:]}
    if roots:
        cl=[m for m in fw if len(m)==L]
        if not cl or not roots<=rot(cl[0]): bad+=1; print('square root not conj', L)
print('squares ok' if not bad else 'BAD')
for m in fw[:9]:
    L=len(m); S=fac(L); out=S-rot(m)
    print(L, len(S), len(rot(m)&S), out)
