import numpy as np, math, sys, itertools
from functools import lru_cache
def coxeter(M):
    n=len(M); B=np.zeros((n,n))
    for i in range(n):
        for j in range(n):
            m=M[i][j]; B[i][j]= 1 if i==j else (-1.0 if m==0 else -math.cos(math.pi/m))  # m=0 means infinity
    gens=[]
    for i in range(n):
        S=np.eye(n)
        for j in range(n): S[i][j]-=2*B[i][j]   # s_i(a_j)=a_j-2B(a_i,a_j)a_i ; matrix acting on coords
        gens.append(S)
    # columns: image of a_j; S[i][j] coefficient of a_i in s_i(a_j)
    G=[]
    for i in range(n):
        S=np.eye(n)
        for j in range(n): S[i][j]=S[i][j]-2*B[i][j]
        G.append(S)
    return G
def key(A): return tuple(np.round(A,6).flatten())
def run(M,theta,L):
    n=len(M); G=coxeter(M); e=np.eye(n)
    elems={key(e):e}; length={key(e):0}; frontier=[e]; word={key(e):()}
    for l in range(1,L+1):
        nf=[]
        for A in frontier:
            for i in range(n):
                B=A@G[i]; k=key(B)
                if k not in length: length[k]=l; elems[k]=B; word[k]=word[key(A)]+(i,); nf.append(B)
        frontier=nf
    def right_desc(k,i):  # l(ws)<l(w) iff w(a_s) negative
        A=elems[k]; col=A[:,i]; return col.max()<1e-9
    def mulr(k,i):
        return key(elems[k]@G[i])
    @lru_cache(maxsize=None)
    def le(u,w):
        if length[u]>length[w]: return False
        if length[u]==length[w]: return u==w
        if length[u]==0: return True
        # pick right descent s of w
        for i in range(n):
            if right_desc(w,i): break
        ws=mulr(w,i)
        if right_desc(u,i): return le(mulr(u,i),ws)
        return le(u,ws)
    # twisted identities: orbit of e under x -> theta(s) x s, keep length<=L
    T={key(e)}; fr=[key(e)]
    while fr:
        nf=[]
        for k in fr:
            for i in range(n):
                B=G[theta[i]]@elems[k]@G[i]; kb=key(B)
                if kb in length and kb not in T: T.add(kb); nf.append(kb)
        fr=nf
    Tl=sorted(T,key=lambda k:length[k])
    below={v:[u for u in Tl if length[u]<length[v] and le(u,v)] for v in Tl}
    cov={v:[u for u in below[v] if not any(length[u]<length[z] and le(u,z) for z in below[v])] for v in Tl}
    mn={};mx={}
    for v in Tl:
        if length[v]==0: mn[v]=mx[v]=0; continue
        mn[v]=min(mn[u] for u in cov[v])+1; mx[v]=max(mx[u] for u in cov[v])+1
    bad=[v for v in Tl if mn[v]!=mx[v]]
    return len(Tl), bad, word, length, mn, mx, cov
if __name__=='__main__':
    # sanity: affine A2 example from the paper
    M=[[1,3,3],[3,1,3],[3,3,1]]; r=run(M,[0,2,1],8); print('A2~',r[0],'nongraded at',[(r[2][v],r[3][v],r[4][v],r[5][v]) for v in r[1]][:3])
    for a in [4,5,6,0]:
        M=[[1,a,2,2],[a,1,3,2],[2,3,1,a],[2,2,a,1]]
        r=run(M,[3,2,1,0],int(sys.argv[1]) if len(sys.argv)>1 else 10)
        print('path',a,3,a,'#T',r[0],'bad',len(r[1]),[(r[2][v],r[3][v],r[4][v],r[5][v]) for v in r[1]][:3],flush=True)
