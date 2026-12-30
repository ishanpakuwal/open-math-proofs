import pickle, sympy as sp
N3,E3,G3=pickle.load(open('q3cert.pkl','rb'))
E,blk,y,Nb,W,U=pickle.load(open('cert4b.pkl','rb'))
X3=sp.symbols('x0:3'); X4=sp.symbols('x0:4')
def polystr(g,X,vars_):
    out=[]
    for mon,c in sp.Poly(g,*X).terms():
        m=" * ".join(f"{vars_[i]} ^ {e}" for i,e in enumerate(mon)) or "1"
        out.append(f"({c} : MvPolynomial (Fin {len(X)}) ℝ) * ({m})")
    return " + ".join(out)
v3=["X 0","X 1","X 2"]
g3="![" + ",\n  ".join(polystr(g,X3,v3) for g in G3) + "]"
e3="![" + ", ".join(str(e) for e in E3) + "]"
M=lambda k: sum(x**k for x in X4)
Q4=sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
q4terms=sp.Poly(Q4,*X4).terms()
q4exp=" +\n    ".join(f"C ({c} : ℝ) * (X 0 ^ {a} * X 1 ^ {b} * X 2 ^ {cc} * X 3 ^ {d})" for (a,b,cc,d),c in q4terms)
eL="[" + ", ".join("[%d,%d,%d,%d]"%e for e in E) + "]"
blkL="[" + ", ".join(str(b) for b in blk) + "]"
offs=[blk.index(b) for b in range(8)]
uL="[" + ",\n  ".join("[" + ", ".join(str(U[k][i]) for i in range(len(E)) if blk[i]==blk[k]) + "]" for k in range(len(E))) + "]"
WL="[" + ", ".join(str(w) for w in W) + "]"
NbL="[" + ", ".join(str(x) for x in Nb) + "]"
ytab="\n".join(f"  | [{a},{b},{c},{d}] => {v}" for (a,b,c,d),v in y.items())
tpl=open('lean/template.lean').read()
for k,v in dict(G3=g3,E3=e3,N3=str(N3),Q4EXP=q4exp,EL=eL,BLKL=blkL,OFFL="["+", ".join(map(str,offs))+"]",UL=uL,WL=WL,NBL=NbL,YTAB=ytab).items():
    tpl=tpl.replace("%%"+k+"%%",v)
open('lean/EvenSymmetricDodecics.lean','w').write(tpl)
