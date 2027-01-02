# Completeness of order-7 main-class representatives:  python3 check7.py reps7.json
# Pairwise non-paratopy (a paratopy invariant separates most pairs; equal-invariant pairs are tested
# directly), autoparatopism group orders recomputed, then sum of 6*(7!)^3/|Aut| compared with the
# number of Latin squares of order 7, 61,479,419,904,000 (McKay-Wanless). Equality means no class is missing.
import json, sys, itertools, math, os
from fractions import Fraction
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from paratopy import conj, isotopisms, autpar
n=7
def cyc(p):
  seen=[0]*n; t=[]
  for i in range(n):
    if not seen[i]:
      k=0;j=i
      while not seen[j]: seen[j]=1;j=p[j];k+=1
      t.append(k)
  return tuple(sorted(t))
def isoinv(L):
  inv=[[0]*n for _ in range(n)]
  for i in range(n):
    for j in range(n): inv[i][L[i][j]]=j
  return tuple(sorted(tuple(sorted(cyc([L[b][inv[a][s]] for s in range(n)]) for b in range(n) if b!=a)) for a in range(n)))
def inv(L): return tuple(sorted(isoinv(conj(L,p)) for p in itertools.permutations(range(3))))
reps=json.load(open(sys.argv[1]))
if isinstance(reps,dict): reps=reps['reps']
for L in reps:
  assert all(sorted(r)==list(range(n)) for r in L) and all(sorted(L[i][j] for i in range(n))==list(range(n)) for j in range(n))
keys=[inv(L) for L in reps]; tested=0
for a,b in itertools.combinations(range(len(reps)),2):
  if keys[a]==keys[b]:
    tested+=1
    assert not any(isotopisms(reps[a],conj(reps[b],p))>0 for p in itertools.permutations(range(3))),(a,b)
auts=[autpar(L) for L in reps]
total=sum(Fraction(6*math.factorial(n)**3,x) for x in auts)
print(len(reps),"squares, pairwise non-paratopic (",tested,"pairs needed a direct test )")
print("autoparatopism orders:",auts)
print("mass sum =",total,"; equals 61479419904000:",total==61479419904000)
