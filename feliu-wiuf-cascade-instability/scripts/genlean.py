import sympy as sp, pickle
Jf,W,Bm,Lm,M,P,c,k=pickle.load(open('lyap.pkl','rb'))
import numpy as np
names='E F1 F2 S0 P0 X1 X2 S1 P1 Y1 Y2'.split()
def q(x):
    x=sp.Rational(x)
    if x.q==1: return f"({x.p}:ℝ)"
    return f"(({x.p}:ℝ)/{x.q})"
def mat(A):
    rows=[", ".join(q(A[i,j]) for j in range(A.shape[1])) for i in range(A.shape[0])]
    return "!![" + ";\n    ".join(rows) + "]"
def vec(v): return "![" + ", ".join(q(x) for x in v) + "]"
# choose z0: eigenvector of P with largest eigenvalue, rounded
Pn=np.array(P.evalf(30).tolist(),dtype=float); w,V=np.linalg.eigh(Pn)
v=V[:,-1]; v=v/np.abs(v).max()
z0=[sp.Rational(round(x*1000),1000) for x in v]
val=(sp.Matrix(z0).T*P*sp.Matrix(z0))[0]; print('zPz',float(val)); assert val>0
# rates order and reactions
rk=['a1E','b1E','c1E','a2E','b2E','c2E','a1F','b1F','c1F','a2F','b2F','c2F']
reac=[('S0 E','X1'),('X1','S0 E'),('X1','S1 E'),('P0 S1','X2'),('X2','P0 S1'),('X2','P1 S1'),
      ('S1 F1','Y1'),('Y1','S1 F1'),('Y1','S0 F1'),('P1 F2','Y2'),('Y2','P1 F2'),('Y2','P0 F2')]
N=sp.zeros(11,12)
for j,(l,r) in enumerate(reac):
    for s in l.split(): N[names.index(s),j]-=1
    for s in r.split(): N[names.index(s),j]+=1
rate_lines=[]
Dr=sp.zeros(12,11)
for j,(l,r) in enumerate(reac):
    sps=l.split(); kk=sp.Rational(k[rk[j]])
    if len(sps)==2:
        a,b=[names.index(s) for s in sps]
        rate_lines.append(f"{q(kk)} * (x {a} * x {b})")
        Dr[j,a]+=kk*c[sps[1]]; Dr[j,b]+=kk*c[sps[0]]
    else:
        a=names.index(sps[0]); rate_lines.append(f"{q(kk)} * x {a}")
        Dr[j,a]+=kk
assert N*Dr==Jf
y0=Bm*sp.Matrix(z0)
sol=N.gauss_jordan_solve(y0)
w0=list(sol[0].subs({t:0 for t in sol[0].free_symbols}))
assert N*sp.Matrix(w0)==y0
cv=[sp.Rational(c[n]) for n in names]
out=f"""import Mathlib
import Cs.Lyap

/-!
# Feliu–Wiuf Motif (j): an unstable unique steady state (data)
Species order: E F1 F2 S0 P0 X1 X2 S1 P1 Y1 Y2 (indices 0..10).
Reactions (mass action), in order:
S0+E→X1, X1→S0+E, X1→S1+E, P0+S1→X2, X2→P0+S1, X2→P1+S1,
S1+F1→Y1, Y1→S1+F1, Y1→S0+F1, P1+F2→Y2, Y2→P1+F2, Y2→P0+F2.
-/

open Matrix

namespace CascData

/-- reaction rate vector (mass action) -/
noncomputable def rate (x : Fin 11 → ℝ) : Fin 12 → ℝ :=
  ![{(","+chr(10)+"    ").join(rate_lines)}]

/-- stoichiometric matrix -/
def N : Matrix (Fin 11) (Fin 12) ℝ :=
  {mat(N)}

/-- the mass-action vector field -/
noncomputable def f (x : Fin 11 → ℝ) : Fin 11 → ℝ := N *ᵥ rate x

/-- the steady state -/
noncomputable def c : Fin 11 → ℝ := {vec(cv)}

/-- derivative of the rate vector at `c` -/
noncomputable def Dr : Matrix (Fin 12) (Fin 11) ℝ :=
  {mat(Dr)}

/-- conservation laws -/
noncomputable def W : Matrix (Fin 5) (Fin 11) ℝ :=
  {mat(W)}

noncomputable def B : Matrix (Fin 11) (Fin 6) ℝ :=
  {mat(Bm)}

noncomputable def L : Matrix (Fin 6) (Fin 11) ℝ :=
  {mat(Lm)}

noncomputable def M : Matrix (Fin 6) (Fin 6) ℝ :=
  {mat(M)}

noncomputable def P : Matrix (Fin 6) (Fin 6) ℝ :=
  {mat(P)}

noncomputable def z0 : Fin 6 → ℝ := {vec(z0)}

/-- Jacobian of `f` at `c` -/
noncomputable def J : Matrix (Fin 11) (Fin 11) ℝ :=
  {mat(Jf)}

/-- reaction-space coordinates of the initial perturbation -/
noncomputable def w0 : Fin 12 → ℝ := {vec(w0)}

end CascData
"""
open('../lean/Data.lean','w').write(out)
print(len(out))
