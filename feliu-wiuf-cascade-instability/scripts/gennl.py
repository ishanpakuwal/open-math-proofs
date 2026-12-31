import pickle,sympy as sp
exec(open('genlean.py').read().split("# choose z0")[0])
names='E F1 F2 S0 P0 X1 X2 S1 P1 Y1 Y2'.split()
reac=[('S0 E','X1'),('X1','S0 E'),('X1','S1 E'),('P0 S1','X2'),('X2','P0 S1'),('X2','P1 S1'),
      ('S1 F1','Y1'),('Y1','S1 F1'),('Y1','S0 F1'),('P1 F2','Y2'),('Y2','P1 F2'),('Y2','P0 F2')]
rk=['a1E','b1E','c1E','a2E','b2E','c2E','a1F','b1F','c1F','a2F','b2F','c2F']
N=sp.zeros(11,12); qv=[]
for j,(l,r) in enumerate(reac):
    for s in l.split(): N[names.index(s),j]-=1
    for s in r.split(): N[names.index(s),j]+=1
    sps=[names.index(s) for s in l.split()]
    qv.append(f"{q(k[rk[j]])} * (e {sps[0]} * e {sps[1]})" if len(sps)==2 else "0")
G=P*Lm*N
out=f"""import Mathlib
import Cs.Lyap
import Cs.Chet
import Cs.Data
import Cs.Main

open Matrix Filter Topology Set

set_option linter.unusedSimpArgs false

namespace CascData

/-- quadratic part of the vector field around `c` -/
noncomputable def qv (e : Fin 11 → ℝ) : Fin 12 → ℝ :=
  ![{", ".join(qv)}]

noncomputable def G : Matrix (Fin 6) (Fin 12) ℝ :=
  {mat(G)}
"""
open('../lean/NLdata.lean','w').write(out)
