import itertools, sympy, json
from fractions import Fraction
from pat import *
def coords(m): return [(x,y) for x in range(m) for y in range(m) if x!=y]
def mcs(m): return list(itertools.product(range(m),repeat=m))
def mcvec(w,C): return [1 if w[x]<w[y] else 0 for (x,y) in C]
def ev(f,w):
    return sum(c*(1 if w[x]<w[y] else 0) for (x,y),c in coef(f).items())
def pivots(T,C):
    # choose pivot coords with invertible minor
    for P in itertools.combinations(C,len(T)):
        M=sympy.Matrix([[coef(f).get(u,0) for u in P] for f in T])
        if M.det()!=0: return list(P)
def make(T,m):
    C=coords(m); P=pivots(T,C); NP=[u for u in C if u not in P]
    face=[w for w in mcs(m) if all(ev(f,w)==0 for f in T)]
    # sort by sparsity
    face.sort(key=lambda w: sum(mcvec(w,NP)))
    # greedy basis on NP coords
    basis=[];rows=[]
    M=sympy.zeros(0,len(NP))
    for w in face:
        v=sympy.Matrix([mcvec(w,NP)])
        M2=M.col_join(v)
        if M2.rank()>M.rank(): M=M2; basis.append(w)
        if M.rank()==len(NP): break
    assert M.rank()==len(NP), (T,m)
    Minv=M.inv()   # rows basis; e_u = sum c_k basis_k  -> c = e_u^T M^{-1}
    span=[]
    for idx,u in enumerate(NP):
        c=Minv[idx,:]   # row idx of M^{-1}: e_idx = sum_k Minv[idx,k] M[k,:]
        den=sympy.ilcm(1,1,*[sympy.fraction(x)[1] for x in c])
        terms=[(int(x*den),basis[k]) for k,x in enumerate(c) if x!=0]
        span.append((u,int(den),terms))
    # block cert
    blocks=[]
    for w in face:
        for s in set(w):
            blocks.append((w,s))
    BM=sympy.Matrix([[1 if w[x]==s else 0 for x in range(m)] for (w,s) in blocks])
    # choose m independent
    sel=[];M=sympy.zeros(0,m)
    for b,(w,s) in enumerate(blocks):
        M2=M.col_join(BM[b,:])
        if M2.rank()>M.rank(): M=M2; sel.append((w,s))
        if M.rank()==m: break
    assert M.rank()==m
    Minv=M.inv(); bl=[]
    for a in range(m):
        c=Minv[a,:]; den=sympy.ilcm(1,1,*[sympy.fraction(x)[1] for x in c])
        bl.append((a,int(den),[(int(x*den),sel[k][0],sel[k][1]) for k,x in enumerate(c) if x!=0]))
    return P,span,bl
if __name__=='__main__':
    tot=0
    for p in patterns():
        if allowed(p[3]):
            P,span,bl=make(p[3],p[2])
            nz=sum(len(t) for _,_,t in span); tot+=nz*len(coords(p[2]))
            print(p[0],p[1],len(span),nz,max(abs(c) for _,_,t in span for c,_ in t),max(d for _,d,_ in span))
    print('work',tot)
