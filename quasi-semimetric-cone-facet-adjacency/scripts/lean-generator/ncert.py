import itertools, sympy
from fractions import Fraction
from scipy.optimize import linprog
from pat import *
from cert import coords
def facets(m):
    L=[]
    for i,j,k in itertools.permutations(range(m),3): L.append(('OT',i,j,k))
    for x,y in itertools.permutations(range(m),2): L.append(('NN',x,y))
    return L
def vec(f,C): c=coef(f); return [c.get(u,0) for u in C]
def find(T,m):
    F,G=T; C=coords(m); Fs=facets(m)
    for H in Fs:
        if H in T: continue
        # pivots for F,G,H
        piv=None
        for P in itertools.combinations(C,3):
            M=sympy.Matrix([[coef(f).get(u,0) for u in P] for f in (F,G,H)])
            if M.det()!=0: piv=P;break
        if piv is None: continue
        Ks=[K for K in Fs]
        # variables a,b,nu_K ; a F + b G - H - sum nu K = 0
        A=[]; 
        cols=[vec(F,C),vec(G,C)]+[[-x for x in vec(K,C)] for K in Ks]
        Aeq=[[cols[j][i] for j in range(len(cols))] for i in range(len(C))]
        beq=vec(H,C)
        r=linprog([0,0]+[1]*len(Ks),A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*len(cols),method='highs')
        if r.status==0:
            x=[Fraction(v).limit_denominator(100) for v in r.x]
            den=sympy.ilcm(1,1,*[v.denominator for v in x]); x=[int(v*den) for v in x]
            # verify: a F + b G = den H + sum nu K
            a,b=x[0],x[1]; ks=[(x[2+t],Ks[t]) for t in range(len(Ks)) if x[2+t]]
            for i,u in enumerate(C):
                lhs=a*vec(F,C)[i]+b*vec(G,C)[i]; rhs=den*vec(H,C)[i]+sum(n*vec(K,C)[i] for n,K in ks)
                assert lhs==rhs
            return H,int(den),a,b,ks,list(piv)
    return None
if __name__=='__main__':
    for p in patterns():
        if not allowed(p[3]):
            print(p[1],p[3],find(p[3],p[2]))
