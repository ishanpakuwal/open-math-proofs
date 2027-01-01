import numpy as np
from meas import *
idx={}
def norm(m):
    if m[0]=='d': return ('d',)+tuple(sorted(m[1:]))
    if m[0]=='a': return ('a',m[1])+tuple(sorted(m[2:]))
    s1=tuple(sorted(m[1:3])); s2=tuple(sorted(m[3:5])); a,b=sorted([s1,s2]); return ('g',)+a+b
for i,m in enumerate(M): idx[norm(m)]=i
perms=[]
for r in (1,-1):
    for k in range(6):
        f=lambda i:(r*i+k)%6
        perms.append([idx[norm((m[0],)+tuple(f(t) for t in m[1:]))] for m in M])
perms=np.array(perms); assert all(sorted(p)==list(range(120)) for p in perms)
G=np.array([grad(m,x0) for m in M])
T=np.array([np.tile([1,0],6),np.tile([0,1],6),np.array([[-p[1],p[0]] for p in P]).flatten()],float).T
T=np.linalg.qr(T)[0]; B=np.linalg.svd(np.eye(12)-T@T.T)[0][:,:9]
Gp=G@B
with open('g.txt','w') as f:
    for i,m in enumerate(M):
        mask=sum(1<<p for p in set(m[1:]))
        f.write(f"{1 if m[0]=='d' else 0} {mask} "+' '.join('%.17g'%v for v in Gp[i])+'\n')
    for p in perms: f.write(' '.join(map(str,p))+'\n')
np.save('B.npy',B)
print('ok')
