exec(open('exact.py').read().split('print(var_max3([[1,0')[0])
import numpy as np
X=[[1,'0.8','0.8'],['0.8',1,'0.4'],['0.8','0.4',1]]
Y=[[1,'0.85','0.8'],['0.85',1,'0.4'],['0.8','0.4',1]]
f=lambda S:[[mpf(x) for x in r] for r in S]
for S in (X,Y):
    M=np.array([[float(x) for x in r] for r in S]); print('eig',np.linalg.eigvalsh(M), 'det', np.linalg.det(M))
vx,ex=var_max3(f(X)); vy,ey=var_max3(f(Y)); print('VarX',mp.nstr(vx,25),'VarY',mp.nstr(vy,25),'diff',mp.nstr(vy-vx,10))
rng=np.random.default_rng(11); d=[]
for rep in range(20):
    G=rng.standard_normal((2_000_000,3))
    a=(G@np.linalg.cholesky(np.array(X,float)).T).max(1).var(); b=(G@np.linalg.cholesky(np.array(Y,float)).T).max(1).var(); d.append(b-a)
print('MC diff',np.mean(d),np.std(d)/np.sqrt(20))
