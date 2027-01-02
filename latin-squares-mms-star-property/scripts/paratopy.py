# Exact paratopy tools for Latin squares: autoparatopism group order and paratopy test.
import itertools, json, sys
from fractions import Fraction
def conj(L,p):
  n=len(L); T=[(i,j,L[i][j]) for i in range(n) for j in range(n)]
  M=[[None]*n for _ in range(n)]
  for t in T:
    a,b,c=t[p[0]],t[p[1]],t[p[2]]; M[a][b]=c
  return M
def isotopisms(L,M):
  """all (alpha,beta,gamma) with M[alpha i][beta j]=gamma(L[i][j])"""
  n=len(L); res=0
  for alpha in itertools.permutations(range(n)):
    for b0 in range(n):
      gamma=[None]*n; ok=True
      for i in range(n):
        s=L[i][0]; t=M[alpha[i]][b0]
        if gamma[s] is None: gamma[s]=t
        elif gamma[s]!=t: ok=False;break
      if not ok or len(set(gamma))<n: continue
      row=M[alpha[0]]; beta=[row.index(gamma[L[0][j]]) for j in range(n)]
      if len(set(beta))<n or beta[0]!=b0: continue
      if all(M[alpha[i]][beta[j]]==gamma[L[i][j]] for i in range(n) for j in range(n)): res+=1
  return res
def autpar(L):
  return sum(isotopisms(L,conj(L,p)) for p in itertools.permutations(range(3)))
def paratopic(L,M):
  return any(isotopisms(L,conj(M,p))>0 for p in itertools.permutations(range(3)))
if __name__=="__main__":
  reps=json.load(open(sys.argv[1])); n=len(reps[0])
  import math
  for a,b in itertools.combinations(range(len(reps)),2):
    assert not paratopic(reps[a],reps[b]),(a,b)
  auts=[autpar(L) for L in reps]
  total=sum(Fraction(6*math.factorial(n)**3,a) for a in auts)
  print("pairwise non-paratopic; |Autpar| =",auts); print("mass sum =",total)
