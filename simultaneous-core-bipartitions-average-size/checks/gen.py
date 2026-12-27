import itertools, sys
from fractions import Fraction
from math import gcd
exec(open('c.py').read().split('if __name__')[0])
def bounded_comps(b,s,M):
    return [v for v in itertools.product(range(M+1),repeat=s) if sum(v)==b]
def pred(s,t,a,b):
    V=bounded_comps(b,s,t//s); n=len(V)
    m=Fraction(sum(v[0] for v in V),n); var=Fraction(sum(v[0]**2 for v in V),n)-m*m
    kU=Fraction(a*(s-a),s-1) if s>1 else 0; kV=Fraction(s*s,s-1)*var
    return Fraction(s*s-1,12)*(kU+kV-1), Fraction(len([1 for _ in itertools.combinations(range(s),a)])*n, s)
N=int(sys.argv[1])
P=[p for n in range(N+1) for p in partitions(n)]
for (s,t) in [(2,4),(2,6),(3,6),(3,9),(4,8)]:
  for a in range(s):
    for b in range(t):
      if gcd(s,abs(a-b))!=1: continue
      pr,cnt=pred(s,t,a,b)
      res=[(l,m) for l in P for m in P if sum(l)+sum(m)<=N and iscore(l,s) and iscore(m,s) and core_s(l,m,s,0,a) and core_s(l,m,t,0,b)]
      half=[r for r in res if sum(r[0])+sum(r[1])<=N//2]
      avg=Fraction(sum(sum(l)+sum(m) for l,m in res),len(res)) if res else None
      st='STABLE' if len(half)==len(res) else 'unstable'
      print(s,t,a,b,len(res),cnt,avg,pr,st,'MATCH' if (st=='STABLE' and avg==pr and len(res)==cnt) else '')
