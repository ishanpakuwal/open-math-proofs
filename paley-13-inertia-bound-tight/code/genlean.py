import pickle,math
exec(open('gen.py').read().split("out=[]")[0].replace("for k in range(13): assert","#"))
pts=[-1200,-1100,-1000,-100,10,35,45,55,80,102,200,400,700,1000,1200]
import sys
only=int(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1]!="all" else None
def lm(M): return '!![' + '; '.join(', '.join(str(x) for x in r) for r in M)+']'
L=[]
L.append("import Mathlib\n\nopen Matrix Finset\n\nnamespace Paley13\n")
L.append("def Wz : Matrix (Fin 13) (Fin 13) ℤ := "+lm(W)+"\n")
L.append("def Nz (a : ℤ) : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of fun i j => (if i = j then a else 0) - 100 * Wz i j\n")
dets=[]
rng=range(len(pts)) if only is None else [only]
for k in rng:
    a=pts[k]; N=mat(a); T,V=cert(N)
    dT=math.prod(T[i][i] for i in range(p)); dV=math.prod(V[i][i] for i in range(p)); assert dV%dT==0; d=dV//dT
    dets.append(d)
    nm=f"P{k}"
    L.append(f"""
def T{k} : Matrix (Fin 13) (Fin 13) ℤ := {lm(T)}
def V{k} : Matrix (Fin 13) (Fin 13) ℤ := {lm(V)}
theorem det{k} : (Nz ({a})).det = {d} := by
  have hmul : T{k} * Nz ({a}) = V{k} := by decide +kernel
  have hT : T{k}.IsLowerTriangular := by
    have h : ∀ p : Fin 13 × Fin 13, p.1 < p.2 → T{k} p.1 p.2 = 0 := by decide +kernel
    intro i j hij; exact h (i, j) hij
  have hV : V{k}.IsUpperTriangular := by
    have h : ∀ p : Fin 13 × Fin 13, p.2 < p.1 → V{k} p.1 p.2 = 0 := by decide +kernel
    intro i j hij; exact h (i, j) hij
  have h1 : T{k}.det = {dT} := by rw [det_of_isLowerTriangular _ hT]; decide +kernel
  have h2 : V{k}.det = {dV} := by rw [det_of_isUpperTriangular hV]; decide +kernel
  have h3 := congrArg Matrix.det hmul
  rw [det_mul, h1, h2] at h3
  omega
""")
open(sys.argv[2] if len(sys.argv)>2 else 'Certs.lean','w').write(''.join(L))
print(dets)
