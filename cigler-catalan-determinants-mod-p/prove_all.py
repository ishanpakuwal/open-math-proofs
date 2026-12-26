"""Automaton proofs for Cigler's Conjectures 12, 13 (corrected) and 14,
arXiv:1902.10468, Section 'conjectures'. Run: python3 prove_all.py
Each run() returns (ok, dimension of reachable span, number of states);
ok=True means the identity holds for ALL values of the outer variables."""
from engine import Prover
from math import comb

def m3(x): return {0:0,1:1,2:-1}[x%3]

# ---------- Conjecture 14 (p=3) ----------
# claim: sum_{k} r(i,k) (-1)^k m(C_k) = 0 for all i>=0,
# r(i,k) = binom(i+k+1, 2k) mod 3 in {0,1,2};  C_k = binom(2k,k) - binom(2k,k+1)
f14=[{'i':1,'k':1,'c':1},{'k':2},{'k':1},{'k':1,'c':1}]
b14=[(0,1),(1,2),(1,3)]
fl14=[(0,lambda x,d:(x+d['k'])%2)]          # parity of k = parity of its base-3 digit sum
def w14(neg,pr,fl):
    if any(neg): return 0
    return pr[0]*(-1)**fl[0]*m3(pr[1]-pr[2])
P14=Prover(3,['i'],'k',f14,b14,fl14,w14)

# ---------- Conjecture 13, eq. (109), corrected sign (p=2) ----------
# claim: sum_{j} r(i,j) u_j = 0 for all i>=0, k>=0, r(i,j)=binom(i+j+k, i-j+1) mod 2,
# u_0=1, u_j=(-1)^j s(j,k) (C_j^{(k)} mod 2) for j>=1,
# s=-1 iff k even and v2(j)<=v2(k);  C_j^{(k)} = binom(2j+k-2,j) - binom(2j+k-2,j-2)
f13=[{'i':1,'j':1,'k':1},{'i':1,'j':-1,'c':1},{'j':2,'k':1,'c':-2},{'j':1},{'j':1,'c':-2}]
b13=[(0,1),(2,3),(2,4)]
def ft(x,d):
    return ('rest',d['j'],d['k']) if x[0]=='start' else x   # lowest bits of j and k
def frace(x,d):                                            # 1: j has its lowest 1-bit first (or tie)
    if x: return x
    return 1 if d['j'] else (2 if d['k'] else 0)
fl13=[(('start',0,0),ft),(True,lambda x,d:x and d['j']==0),(0,frace)]
def w13(neg,pr,fl,corrected=True):
    if neg[0] or neg[1]: return 0
    (st,jpar,kpar),jz,race=fl
    if jz: u=1
    else:
        if neg[2]: return 0
        c=(pr[1]+(0 if neg[4] else pr[2]))%2
        if corrected: s=-1 if (kpar==0 and race==1) else 1
        else: s=-1 if kpar==0 else 1                       # Cigler's (-1)^(k-1)
        u=(-1)**jpar*s*c
    return pr[0]*u
P13=Prover(2,['i','k'],'j',f13,b13,fl13,w13)
P13orig=Prover(2,['i','k'],'j',f13,b13,fl13,lambda a,b,c:w13(a,b,c,False))

# ---------- Conjecture 12 (p=2) ----------
# claim: sum_k a(i,k) b(k,j) = delta_ij,  a(i,k)=(-1)^(i-k)(binom(i+k,i-k) mod 2),
# b(k,j)=C_{k-j}^{(2j+1)} mod 2 = [k=j] + [k>j](binom(2k-1,k-j)+binom(2k-1,k-j-2) mod 2)
f12=[{'i':1,'k':1},{'i':1,'k':-1},{'k':2,'c':-1},{'k':1,'j':-1},{'k':1,'j':-1,'c':-2}]
b12=[(0,1),(2,3),(2,4)]
def flow(x,d): return ('rest',(d['i']+d['k'])%2) if x[0]=='start' else x
fl12=[(('start',0),flow),(True,lambda x,d:x and d['k']==d['j']),
      (True,lambda x,d:x and d['i']==d['j']),(True,lambda x,d:x and d['k']==0)]
def w12(neg,pr,fl,delta_on=True):
    (st,sg),keqj,ieqj,kz=fl
    delta=-1 if (delta_on and ieqj and kz) else 0
    if neg[1] or neg[3]: return delta
    if keqj: b=1
    else:
        if neg[2]: return delta
        b=(pr[1]+(0 if neg[4] else pr[2]))%2
    return (-1)**sg*pr[0]*b+delta
P12=Prover(2,['i','j'],'k',f12,b12,fl12,w12)

if __name__=="__main__":
    for name,P in [("Conjecture 14",P14),("Conjecture 13 (109), corrected sign",P13),
                   ("Conjecture 13 (109), sign as stated",P13orig),("Conjecture 12",P12)]:
        print(name, "-> (identity holds for all inputs, span dim, states) =", P.run())
    # sanity: the automaton reproduces direct sums, including NONZERO ones
    def C(n,k): return 1 if n==0 else k*comb(2*n+k-1,n)//(n+k)
    print("Conj 14 automaton = direct sum, i<200:",
          all(P14.eval([i])==sum((comb(i+k+1,2*k)%3)*(-1)**k*m3(C(k,1)) for k in range(i+2)) for i in range(200)))
    def br13o(i,k): return sum((comb(i+j+k,i-j+1)%2 if i>=j-1 else 0)*(-1)**j*(1 if j==0 else (-1)**(k-1)*(C(j,k)%2)) for j in range(i+2))
    vals=[(P13orig.eval([i,k]),br13o(i,k)) for i in range(30) for k in range(1,30)]
    print("Conj 13 as-stated automaton = direct sum:",all(a==b for a,b in vals),"; nonzero sums:",sum(1 for a,b in vals if b))
    P12nd=Prover(2,['i','j'],'k',f12,b12,fl12,lambda a,b,c:w12(a,b,c,False)); P12nd.run()
    vals=[(P12nd.eval([i,j]),sum((-1)**(i-k)*(comb(i+k,i-k)%2)*(C(k-j,2*j+1)%2) for k in range(j,i+1))) for i in range(30) for j in range(30)]
    print("Conj 12 (no delta) automaton = direct sum:",all(a==b for a,b in vals),"; nonzero sums:",sum(1 for a,b in vals if b))
