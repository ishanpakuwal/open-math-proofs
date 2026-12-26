"""Certificate of the counterexample under Definition 3.1 of Habib Zadeh–Sra (true discrepancy seminorms),
without using their Theorem 4.3.  Needs: verify.py (rigorous upper bounds S_k via ||A - alpha I||_(k)),
lower_exact.py (exact trace-zero orthonormal systems giving lower bounds L_k)."""
import sympy as sp, numpy as np, io, contextlib
# --- upper bounds S_k (elementary: s_k <= ||A - alpha I||_(k) for every alpha) and LHS from verify.py
src=open('verify.py').read().split("sA=[(0,0)]")[0]
exec(src)
SA=[0]+[semi_bounds(A,As,k)[1] for k in range(1,4)]
SB=[0]+[semi_bounds(B,Bs,k)[1] for k in range(1,4)]
C=(As*Bs-Bs*As).applyfunc(sp.expand); LHS=kyfan_lo(C,3)
# --- exact lower bounds L_k from explicit feasible systems
buf=io.StringIO()
with contextlib.redirect_stdout(buf): exec(open('lower_exact.py').read())
L={k:v for k,v in res.items()}
LA=[0,L[('A',1)],L[('A',2)]]; LB=[0,L[('B',1)],L[('B',2)],L[('B',3)]]
f=lambda x: float(sp.N(x,20))
print("S_A",[f(x) for x in SA]); print("S_B",[f(x) for x in SB])
print("L_A",[f(x) for x in LA]); print("L_B",[f(x) for x in LB])
ok=True
def need(cond,txt):
    global ok; r=bool(cond); ok&=r; print(("OK   " if r else "FAIL ")+txt)
# true delta(B) decreasing and delta_3(B) >= 0
need(2*LB[1]>=SB[2],"delta1(B) >= delta2(B)   [2 L1(B) >= S2(B)]")
need(2*LB[2]>=SB[1]+SB[3],"delta2(B) >= delta3(B)   [2 L2(B) >= S1(B)+S3(B)]")
need(LB[3]>=SB[2],"delta3(B) >= 0           [L3(B) >= S2(B)]")
# true delta(A) in decreasing order (delta3(A) may be negative)
need(2*LA[1]>=SA[2],"delta1(A) >= delta2(A)   [2 L1(A) >= S2(A)]")
need(2*LA[2]>=SA[1]+SA[3],"delta2(A) >= delta3(A)   [2 L2(A) >= S1(A)+S3(A)]")
DA=[SA[i]-SA[i-1] for i in range(1,4)]; DB=[SB[i]-SB[i-1] for i in range(1,4)]
need(DA[0]>=DA[1]>=DA[2]>=0,"D(A) = differences of S_A decreasing and nonnegative")
RHS=2*sum(DA[i]*DB[i] for i in range(3))
print("LHS = ||[A,B]||_* >=",f(LHS),"   2*sum delta_i(A)delta_i(B) <= 2*sum D_i(A)D_i(B) =",f(RHS))
need(LHS>RHS,"weak majorization fails at k=3 (Definition 3.1 reading)")
print("CERTIFIED (Definition 3.1)" if ok else "NOT CERTIFIED")
