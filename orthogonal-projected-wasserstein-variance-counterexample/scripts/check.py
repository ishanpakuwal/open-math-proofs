import numpy as np, itertools
X=np.array([[1,0],[0,1],[-1,0],[0,-1.]])
for Y in (np.array([[2,1],[-1,2],[-2,-1],[1,-2.]]), np.array([[1,1],[-1,1],[-1,-1],[1,-1.]])):
    def f(th,p=2):
        v=np.array([np.cos(th),np.sin(th)])
        ix=np.argsort(X@v); iy=np.argsort(Y@v)
        return np.mean(np.linalg.norm(X[ix]-Y[iy],axis=1)**p)
    ths=np.linspace(0,np.pi,40001)[:-1]+1e-7
    F=np.array([f(t) for t in ths]); F90=np.array([f(t+np.pi/2) for t in ths])
    vals,cnt=np.unique(np.round(F,9),return_counts=True)
    print(Y.tolist(),'sym err',abs(F-F90).max(),'values',vals,'fractions',cnt/len(F),'Var',F.var())
