import itertools, sympy
from fractions import Fraction
def rg_lists(L):
    out=[]
    def rec(pre,k):
        if len(pre)==L: out.append((tuple(pre),k)); return
        for v in range(k+1):
            rec(pre+[v], k+1 if v==k else k)
    rec([],0); return out
# facet: ('OT',i,j,k) or ('NN',x,y); coef dict on (x,y)
def coef(f):
    if f[0]=='OT':
        _,i,j,k=f; return {(i,k):1,(k,j):1,(i,j):-1}
    _,x,y=f; return {(x,y):1}
def valid(f):
    return len(set(f[1:]))==len(f)-1
def patterns():
    P=[]
    for ws,m in rg_lists(6):
        F=('OT',)+ws[:3]; G=('OT',)+ws[3:]
        if valid(F) and valid(G) and F!=G: P.append(('OO',ws,m,[F,G]))
    for ws,m in rg_lists(5):
        F=('OT',)+ws[:3]; G=('NN',)+ws[3:]
        if valid(F) and valid(G): P.append(('ON',ws,m,[F,G]))
        F=('NN',)+ws[:2]; G=('NN',)+ws[2:4]
        if valid(F) and valid(G) and F!=G and ws[4] not in ws[:2]: P.append(('NNz',ws,m,[F,G]))
    P.append(('S_OT',(0,1,2),3,[('OT',0,1,2)]))
    P.append(('S_NN',(0,1),2,[('NN',0,1)]))
    return P
def conflict(F,G):
    a,b=coef(F),coef(G)
    return any(a[u]*b[u]<0 for u in a if u in b)
def nnchain(F,G):
    if F[0]=='NN' and G[0]=='NN':
        return F[2]==G[1] or G[2]==F[1]
    return False
def allowed(T):
    if len(T)==1: return True
    return not conflict(*T) and not nnchain(*T)
if __name__=='__main__':
    P=patterns()
    from collections import Counter
    print(len(P), Counter((p[0],p[2],allowed(p[3])) for p in P))
