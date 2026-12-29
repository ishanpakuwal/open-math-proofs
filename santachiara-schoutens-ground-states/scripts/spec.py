import sys, numpy as np
sys.argv=[sys.argv[0],sys.argv[1]]
exec(open('alg.py').read().split("def ac(A,B)")[0])
def ac(A,B): return A@B+B@A
L=int(sys.argv[1])
cf,M,J0,Jp,F=build(L,X1)
U,Dn=M[1],M[-1]
H=ac(U.T,U)+J0
H2=ac(Dn.T,Dn)-J0
from mom import T
ix={s:i for i,s in enumerate(cf)}
Tm=np.zeros((len(cf),len(cf)))
for j,s in enumerate(cf):
    t,sg=T(s,L); Tm[ix[t],j]=sg
secs=sorted(set((nup(s),ndn(s)) for s in cf))
print('H consistency (two diagonal relations) on F<=L-2:', np.abs((H-H2)[:,F<=L-2]).max())
print('[H,Qu]-Qu:',np.abs((H@U-U@H-U)[:,F<=L-3]).max())
for sec in secs:
    idx=[i for i,s in enumerate(cf) if (nup(s),ndn(s))==sec]
    if sum(sec)>L-2: continue
    h=H[np.ix_(idx,idx)]; t=Tm[np.ix_(idx,idx)]
    w,v=np.linalg.eigh(h)
    # translation eigenvalues of eigenvectors (degeneracies: report pairs)
    tv=[]
    for k in range(len(w)):
        x=v[:,k]; tv.append(np.round(x@t@x,3))
    print(sec, sorted(zip(np.round(w,3),tv)))
