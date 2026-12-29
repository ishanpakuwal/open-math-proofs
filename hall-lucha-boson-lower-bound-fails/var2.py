import numpy as np, sys
sys.argv=[sys.argv[0],sys.argv[1],sys.argv[2],'0']
exec(open('var.py').read().split("I=np.eye(n)")[0])
I=np.eye(n)
betas=[float(x) for x in sys.argv_b] if False else [0.3,0.1,-0.3,-0.8,-1.5,-3]
basis=[I]+[I-bt*np.outer(w,w) for bt in betas for w in dirs_k]
k=len(basis)
S=np.array([[ov(basis[i],basis[j]) for j in range(k)] for i in range(k)])
H=np.array([[hel(basis[i],basis[j]) for j in range(k)] for i in range(k)])
# symmetrized vectors
vecs=[np.eye(k)[0]]+[np.concatenate([[0],np.kron(np.eye(len(betas))[q],np.ones(N))]) for q in range(len(betas))]
V=np.array(vecs).T
from scipy.linalg import eigh
print(N,m,'lowest:',eigh(V.T@H@V,V.T@S@V,eigvals_only=True)[0])
