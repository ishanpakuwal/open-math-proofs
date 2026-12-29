import numpy as np, itertools, sys
exec(open('toric_codes_f8.py').read().split('P4=')[0])
M=np.array([[mul(a,b) for b in range(8)] for a in range(8)],dtype=np.uint8)
pts=[(x,y) for x in range(1,8) for y in range(1,8)]
def gen(P): return np.array([[mul(pw(x,a),pw(y,b)) for (x,y) in pts] for (a,b) in P],dtype=np.uint8)
def wd(P):
    G=gen(P); acc=np.zeros((1,49),dtype=np.uint8)
    for i in range(len(P)):
        T=M[:,G[i]]  # 8 x 49 : coef c times row
        acc=(acc[:,None,:]^T[None,:,:]).reshape(-1,49)
    w=(acc!=0).sum(1)
    return np.bincount(w,minlength=50)
exec(open('affine_search.py').read().split("r=affeq")[0])
a=wd(P74); b=wd(P77); print((a==b).all(), a[:30].tolist())
a=wd(P76); b=wd(P75); print((a==b).all())
