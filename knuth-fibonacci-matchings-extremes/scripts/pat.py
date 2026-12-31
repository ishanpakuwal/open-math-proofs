import numpy as np, itertools
def mats():
    M0=np.zeros((8,8));M1=np.zeros((8,8))
    for s in range(8):
        M0[s, s>>1]+=1
        for d in (-1,0,1):
            b=1<<(d+1)
            if s&b: continue
            M1[s,(s|b)>>1]+=1
    return M0,M1
M0,M1=mats()
alpha=(3+7**0.5)**(1/3)
best=[]
for p in range(1,15):
    for bits in itertools.product((0,1),repeat=p):
        if bits[0]!=1: continue
        M=np.eye(8)
        for b in bits: M=M@(M1 if b else M0)
        rho=max(abs(np.linalg.eigvals(M)))
        best.append((rho**(1/p),''.join(map(str,bits))))
best.sort(reverse=True)
print('alpha',alpha)
for x in best[:12]: print(x)
