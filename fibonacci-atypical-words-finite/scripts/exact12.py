# conditions used in the proof that every factor of length L is typical (trims <= 1 letter per side)
def fib(n):
    a,b='a','ab'
    while len(b)<n: a,b=b,b+a
    return b[:n]
F=fib(5000)
for L in (10,11,12):
  bad=[]
  for u in sorted(set(F[i:i+L] for i in range(len(F)-L))):
    m=u[1:-1]
    ok=('abab' in m or 'baba' in m) and any(t in m for t in ('abaaba','aabaab','baabaa')) and all(t in m for t in ('aab','aba','baa'))
    if not ok: bad.append(u)
  print(L,'fail:',bad)
