from fractions import Fraction as F
import sys
k=int(sys.argv[1]); M=2**k
# N(e)=#{bc=e}
N=[0]*M
for b in range(M):
  for c in range(M): N[b*c%M]+=1
Q=[0]*M
for a in range(M):
  for d in range(M): Q[d]+=N[(d-a*a)%M]
def v(d):
  if d==0: return k
  j=0
  while d%2==0: d//=2; j+=1
  return j
seen={}
for d in range(M):
  j=v(d); key=(j, (d>>j)%8 if d else None)
  r=F(Q[d],M*M); seen.setdefault(key,set()).add(r)
for key in sorted(seen,key=lambda x:(x[0],x[1] or 0)): print(key, [str(x) for x in seen[key]])
