import numpy as np, sys
from functools import lru_cache
# exact integer reflection rep of affine C3 via a generalized Cartan matrix
A=[[2,-1,0,0],[-2,2,-1,0],[0,-1,2,-2],[0,0,-1,2]]  # a_ij: s_i(alpha_j)=alpha_j - a_ij alpha_i ; products: a01a10=2 (m=4), a12a21=1, a23a32=2
n=4
G=[]
for i in range(n):
    S=np.eye(n,dtype=np.int64)
    for j in range(n): S[i][j]-=A[i][j]
    G.append(S)
# check orders
def order(M):
    P=np.eye(n,dtype=np.int64)
    for k in range(1,50):
        P=P@M
        if (P==np.eye(n,dtype=np.int64)).all(): return k
for i in range(n):
    print([order(G[i]@G[j]) for j in range(n)])
theta=[3,2,1,0]; L=int(sys.argv[1])
key=lambda M: M.tobytes()
e=np.eye(n,dtype=np.int64)
elems={key(e):e}; length={key(e):0}; word={key(e):()}; fr=[e]
for l in range(1,L+1):
    nf=[]
    for M in fr:
        for i in range(n):
            B=M@G[i]; k=key(B)
            if k not in length: length[k]=l; elems[k]=B; word[k]=word[key(M)]+(i,); nf.append(B)
    fr=nf
print('ball sizes',[sum(1 for v in length.values() if v==l) for l in range(L+1)])
def rdesc(k,i): return (elems[k][:,i]<=0).all()
mulr=lambda k,i: key(elems[k]@G[i])
@lru_cache(maxsize=None)
def le(u,w):
    if length[u]>length[w]: return False
    if length[u]==length[w]: return u==w
    if length[u]==0: return True
    i=next(i for i in range(n) if rdesc(w,i)); ws=mulr(w,i)
    return le(mulr(u,i),ws) if rdesc(u,i) else le(u,ws)
T={key(e)}; fr=[key(e)]
while fr:
    nf=[]
    for k in fr:
        for i in range(n):
            kb=key(G[theta[i]]@elems[k]@G[i])
            if kb in length and kb not in T: T.add(kb); nf.append(kb)
    fr=nf
Tl=sorted(T,key=lambda k:(length[k],word[k]))
below={v:[u for u in Tl if length[u]<length[v] and le(u,v)] for v in Tl}
cov={v:[u for u in below[v] if not any(length[u]<length[z] and le(u,z) for z in below[v])] for v in Tl}
mn={};mx={};best={}
for v in Tl:
    if length[v]==0: mn[v]=mx[v]=0; continue
    mn[v]=min(mn[u] for u in cov[v])+1; mx[v]=max(mx[u] for u in cov[v])+1
bad=[v for v in Tl if mn[v]!=mx[v]]
print('#T',len(Tl),'lengths',sorted(set(length[v] for v in Tl)))
for v in bad[:2]:
    print('bad',word[v],length[v],mn[v],mx[v])
    # print chains
    def chains(v):
        if length[v]==0: return [[v]]
        return [c+[v] for u in cov[v] for c in chains(u)]
    cs=chains(v); short=min(cs,key=len); long_=max(cs,key=len)
    print(' short',[ (word[x],length[x]) for x in short]); print(' long',[(word[x],length[x]) for x in long_])
P=np.eye(n,dtype=np.int64)[::-1]
def twinv(k): M=elems[k]; return (P@M@P@M==np.eye(n,dtype=np.int64)).all()
v=bad[0]
def chains(v):
    if length[v]==0: return [[v]]
    return [c+[v] for u in cov[v] for c in chains(u)]
cs=chains(v); short=min(cs,key=len); long_=max(cs,key=len)
for C in (short,long_):
    for x,y in zip(C,C[1:]):
        mid=[z for z in length if length[x]<length[z]<length[y] and le(x,z) and le(z,y)]
        print(word[x],'->',word[y],'between:',len(mid),'twinv:',[word[z] for z in mid if twinv(z)],'inT:',[word[z] for z in mid if z in T])
print('-----')
x8=short[-2]
det=lambda k: round(np.linalg.det(elems[k]))
cand=[z for z in length if length[x8]<length[z]<length[v] and twinv(z) and det(z)==1]
print('candidates (twinv, det 1, length 9-11):',[(word[z],z in T,le(x8,z),le(z,v)) for z in cand])
# up-closure of x8 within length<=10 via all reflections: reflections = elements t with t^2=1 & conj of gens
refl=set()
for k in length:
    if length[k]<=5:
        for i in range(n):
            refl.add(key(elems[k]@G[i]@np.linalg.inv(elems[k]).round().astype(np.int64)))
up={x8}; fr=[x8]
while fr:
    nf=[]
    for a in fr:
        for c in length:
            if length[a]<length[c]<=10 and key(np.linalg.inv(elems[a]).round().astype(np.int64)@elems[c]) in refl and c not in up:
                up.add(c); nf.append(c)
    fr=nf
print('up-closure size',len(up),'check vs le:',all(le(x8,c) for c in up), sum(1 for c in length if length[c]<=10 and le(x8,c)))
# certificate test: for a in up, c not in up, len(a)<len(c)<=10: does a^-1 c pass (t^2=1, det -1, rank(t-I)==1)?
bad_cert=0
for a in up:
    Ai=np.linalg.inv(elems[a]).round().astype(np.int64)
    for c in length:
        if length[a]<length[c]<=10 and c not in up:
            t=Ai@elems[c]
            if (t@t==np.eye(n,dtype=np.int64)).all() and round(np.linalg.det(t))==-1 and np.linalg.matrix_rank(t-np.eye(n))==1: bad_cert+=1
print('non-reflections passing certificate:',bad_cert)
