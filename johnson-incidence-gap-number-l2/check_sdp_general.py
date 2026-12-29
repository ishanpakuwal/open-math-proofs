import itertools,sys,cvxpy as cp,numpy as np
q=int(sys.argv[1]); t=int(sys.argv[2]); s=int(sys.argv[3])
A=list(itertools.combinations(range(q),t)); B=list(itertools.combinations(range(q),s))
P=A+B; N=len(P); ia={a:i for i,a in enumerate(A)}; ib={b:len(A)+i for i,b in enumerate(B)}
G=cp.Variable((N,N),PSD=True); mu=cp.Variable()
d=lambda i,j:G[i,i]+G[j,j]-2*G[i,j]
cons=[]
for a in A:
    for b in B:
        if set(b)<=set(a): cons.append(d(ia[a],ib[b])==1)
        else: cons.append(d(ia[a],ib[b])>=mu)
pr=cp.Problem(cp.Maximize(mu),cons); pr.solve(solver='CLARABEL')
print(q,t,'mu',mu.value,'ratio',np.sqrt(mu.value))
