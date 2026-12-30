# Exact check (sympy, rational arithmetic) of both answers.
import sympy as sp, itertools, os
H=os.path.dirname(os.path.abspath(__file__))
def Q(n):
    X=sp.symbols('x0:%d'%n); M=lambda k: sum(x**k for x in X)
    return X, sp.expand((M(2)**3-5*M(2)*M(4)+6*M(6))*(M(2)**3-7*M(2)*M(4)+12*M(6)))
# Part 1: Q_3 = sum c_i g_i^2 with c_i > 0 rational
X,Q3=Q(3); ns={'x0':X[0],'x1':X[1],'x2':X[2]}
tot=0; pos=True
for line in open(os.path.join(H,'..','q3_sos.txt')):
    c,g=line.split(' * (',1); c=sp.Rational(c); g=sp.sympify(g.rsplit(')**2',1)[0],locals=ns)
    pos&= c>0; tot+=c*g**2
print("Q_3: coefficients positive:",pos,"| identity exact:",sp.expand(tot-Q3)==0)
# Part 2: S_4-symmetric functional L on degree-12 forms, L(x^a)=0 unless all a_i even,
# L(x^a)=y[sorted a]. Check L(Q_4)<0 and L(p^2)>0 for every nonzero sextic p.
y={(0,0,0,12):1073,(0,0,2,10):500,(0,0,4,8):453,(0,0,6,6):439,(0,2,2,8):178,
   (0,2,4,6):163,(0,4,4,4):153,(2,2,2,6):60,(2,2,4,4):57}
X,Q4=Q(4); n=4
LQ=sum(v*y[tuple(sorted(e))] for e,v in sp.Poly(Q4,*X).terms())
mons=[e for e in itertools.product(range(7),repeat=n) if sum(e)==6]
classes={}
for e in mons: classes.setdefault(tuple(a%2 for a in e),[]).append(e)
pd=True
for c,L in classes.items():   # p^2 splits over parity classes; cross terms have an odd exponent, so L kills them
    Mm=sp.Matrix(len(L),len(L),lambda i,j: y[tuple(sorted(a+b for a,b in zip(L[i],L[j])))])
    pd&=all(Mm[:k,:k].det()>0 for k in range(1,len(L)+1))
print("Q_4: L(Q_4) =",LQ,"| all 8 moment matrices positive definite:",pd)
