# real particles, centre-bulk example: M=30,k=6 clusters, intra distance eta; multistart + exact 1D descent
import numpy as np
rng=np.random.default_rng(1)
def build(sz,d,eta):
    lab=np.repeat(range(len(sz)),sz); D=np.array(d,float)[np.ix_(lab,lab)]; D[lab[:,None]==lab[None,:]]=eta; np.fill_diagonal(D,1); return lab,D
def desc(x,D):
    n=len(x); W=1/D**2; np.fill_diagonal(W,0); P=1/D; np.fill_diagonal(P,0)
    L=np.diag(W.sum(1))-W; Li=np.linalg.pinv(L)
    for _ in range(300):
        S=np.sign(x[:,None]-x[None,:]); y=Li@(P*S).sum(1)
        if abs(y-x).max()<1e-12: break
        x=y
    A=abs(x[:,None]-x[None,:]); return (((A/D-1)**2)[np.triu_indices(n,1)]).sum(),x
D0=20;a=19;q=9
d=np.array([[0,a,a,D0,D0],[a,0,D0,q,D0],[a,D0,0,D0,q],[D0,q,D0,0,D0],[D0,D0,q,D0,0]])
lab,D=build([30,6,6,1,1],d,.05)
best=[]
for t in range(1500):
    c=rng.normal(size=5)*20 if t%2 else rng.choice([-1,0,1],5)*20+rng.normal(size=5)*3
    best.append(desc(c[lab]+rng.normal(size=len(lab))*rng.choice([.05,1,8]),D))
best.sort(key=lambda t:t[0])
print([(round(e,6),round(np.ptp(x)/D0,5)) for e,x in best[:6]]); 
