import numpy as np, sys
from scipy.linalg import expm
exec(open('cd.py').read().split("d=int(sys.argv[1])")[0])
def paley6():
    # symmetric conference matrix order 6 from GF(5)
    q=5; chi=lambda x: 0 if x%q==0 else (1 if pow(x,(q-1)//2,q)==1 else -1)
    Q=np.array([[chi(j-i) for j in range(q)] for i in range(q)])
    C=np.zeros((6,6)); C[0,1:]=1; C[1:,0]=1; C[1:,1:]=Q; return C
def conf8():
    q=7; chi=lambda x: 0 if x%q==0 else (1 if pow(x,(q-1)//2,q)==1 else -1)
    Q=np.array([[chi(j-i) for j in range(q)] for i in range(q)])
    C=np.zeros((8,8)); C[0,1:]=1; C[1:,0]=-1; C[1:,1:]=Q; return C
def circ7():
    # W(7,4): first row with support {0,1,2,4}? search signs
    import itertools
    for sup in itertools.combinations(range(7),4):
        for sg in itertools.product([1,-1],repeat=4):
            r=np.zeros(7); r[list(sup)]=sg
            W=np.array([np.roll(r,k) for k in range(7)])
            if np.allclose(W@W.T,4*np.eye(7)): return W
for name,W in [('paley6',paley6()),('conf8',conf8()),('circ7',circ7())]:
    if W is None: print(name,'none'); continue
    k=(W[0]!=0).sum(); U=W/np.sqrt(k); n=len(U)
    print(name, np.allclose(U@U.T,np.eye(n)), 'f=',f(U))
    rng=np.random.default_rng(0); res=[]
    for trial in range(20):
        A=rng.normal(size=(n,n)); Om=(A-A.T)/2; Om*=1e-3/np.linalg.norm(Om)
        V=descend(expm(Om)@U.copy()); res.append(round(f(V),4))
    print(sorted(set(res)))
