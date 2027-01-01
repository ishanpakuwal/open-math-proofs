import numpy as np,itertools,sys
p=13; Q={(x*x)%p for x in range(1,p)}
E=[(i,j) for i in range(p) for j in range(i+1,p) if (j-i)%p in Q]
I=np.array([e[0] for e in E]); J=np.array([e[1] for e in E])
def mat(w):
    W=np.zeros((p,p)); W[I,J]=w; W[J,I]=w; return W
rng=np.random.default_rng(int(sys.argv[1]))
best=-9
for t in range(int(sys.argv[2])):
    w=rng.normal(size=39)*np.exp(rng.normal(size=39)*float(sys.argv[3]))
    w/=np.linalg.norm(w); lr=0.05
    for it in range(3000):
        ev,V=np.linalg.eigh(mat(w))
        # soft objective: push 4th smallest up; use average gradient of eigs 3 (and 2 if close)
        k=3; g=2*V[I,k]*V[J,k]
        w=w+lr*g; w/=np.linalg.norm(w)
        if it%500==499: lr*=0.6
    ev=np.linalg.eigvalsh(mat(w))
    if ev[3]>best: best=ev[3]; print(t,'lambda4',best,'npos',(ev>1e-9).sum(),flush=True)
