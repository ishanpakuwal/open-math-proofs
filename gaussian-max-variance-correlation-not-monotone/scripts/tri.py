exec(open('exact.py').read().split('print(var_max3([[1,0')[0])
import random
def tri(S):
    d=[sqrt(2*(1-mpf(S[i][j]))) for i,j in ((0,1),(0,2),(1,2))]
    P=sum(d); s=P/2; A=sqrt(s*(s-d[0])*(s-d[1])*(s-d[2]))
    return 1+A/pi-P**2/(8*pi), P/(2*sqrt(2*pi))
random.seed(1); mx=0
for t in range(200):
    c,a,b=[random.uniform(-0.9,0.99) for _ in range(3)]
    import numpy as np
    if np.linalg.eigvalsh(np.array([[1,c,a],[c,1,b],[a,b,1]])).min()<1e-4: continue
    S=[[1,c,a],[c,1,b],[a,b,1]]; v,e=var_max3([[mpf(x) for x in r] for r in S]); v2,e2=tri(S)
    mx=max(mx,abs(v-v2),abs(e-e2))
print('max err',mx)
