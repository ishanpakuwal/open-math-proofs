# Main-class representatives of order-7 Latin squares; completeness by the mass formula.
import random, itertools, json, math, sys, time
from fractions import Fraction
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from paratopy import conj, isotopisms, autpar
n=7; TOTAL=61479419904000; UNIT=6*math.factorial(n)**3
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
  res=[]
  for a in range(n):
    row=[]
    for b in range(n):
      if a!=b: row.append(cyc([L[b][inv[a][s]] for s in range(n)]))
    res.append(tuple(sorted(row)))
  return tuple(sorted(res))
def inv(L): return tuple(sorted(isoinv(conj(L,p)) for p in itertools.permutations(range(3))))
# Jacobson-Matthews
def jm_init():
  return [[(i+j)%n for j in range(n)] for i in range(n)]
class JM:
  def __init__(s,L):
    s.n=n; s.cube=[[[0]*n for _ in range(n)] for _ in range(n)]
    for i in range(n):
      for j in range(n): s.cube[i][j][L[i][j]]=1
    s.improper=None
  def step(s):
    c=s.cube
    if s.improper is None:
      while True:
        x,y,z=random.randrange(n),random.randrange(n),random.randrange(n)
        if c[x][y][z]==0: break
      x1=[i for i in range(n) if c[i][y][z]==1][0]
      y1=[j for j in range(n) if c[x][j][z]==1][0]
      z1=[k for k in range(n) if c[x][y][k]==1][0]
    else:
      x,y,z,x1s,y1s,z1s=s.improper
      x1=random.choice(x1s); y1=random.choice(y1s); z1=random.choice(z1s)
    for (a,b,d,v) in [(x,y,z,1),(x,y1,z1,1),(x1,y,z1,1),(x1,y1,z,1),(x1,y,z,-1),(x,y1,z,-1),(x,y,z1,-1),(x1,y1,z1,-1)]:
      c[a][b][d]+=v
    if c[x1][y1][z1]==-1:
      s.improper=(x1,y1,z1,[i for i in range(n) if c[i][y1][z1]==1],[j for j in range(n) if c[x1][j][z1]==1],[k for k in range(n) if c[x1][y1][k]==1])
    else: s.improper=None
  def square(s):
    return [[[k for k in range(n) if s.cube[i][j][k]==1][0] for j in range(n)] for i in range(n)]
classes={}; reps=[]; auts=[]; mass=Fraction(0)
def add(L,src):
  global mass
  k=inv(L)
  for idx in classes.get(k,[]):
    if any(isotopisms(reps[idx],conj(L,p))>0 for p in itertools.permutations(range(3))): return False
  a=autpar(L); reps.append(L); auts.append(a); classes.setdefault(k,[]).append(len(reps)-1)
  mass+=Fraction(UNIT,a)
  print(f"class {len(reps)} aut {a} src {src} mass {float(mass/TOTAL):.6f}",flush=True)
  return True
if __name__=="__main__":
  random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
  add(jm_init(),'cyclic')
  j=JM(jm_init()); t0=time.time(); samples=0
  limit=float(sys.argv[2]) if len(sys.argv)>2 else 1200
  while mass<TOTAL and time.time()-t0<limit:
    for _ in range(300): j.step()
    while j.improper is not None: j.step()
    add(j.square(),'jm'); samples+=1
  print("samples",samples,"classes",len(reps),"missing mass",TOTAL-mass, "=", float((TOTAL-mass)/UNIT),"x UNIT")
  json.dump({'reps':reps,'auts':auts},open('reps7_jm.json','w'))
