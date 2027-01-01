import numpy as np, itertools, time, sys, pickle
exec(open('dec.py').read().split('# random search')[0])
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix, vstack, hstack
D,groups,combos=pickle.load(open('combos.pkl','rb'))
ny=len(subs)
import itertools as it
act=[];kk=0
for S_ in it.combinations(range(7),4):
    for x_ in it.product([0,1],repeat=4):
        if any(x_): act.append(kk)
        kk+=1
Aa=A[act]
out=open('lmilp_%s.log'%sys.argv[1],'a')
start=int(sys.argv[1]) if len(sys.argv)>1 else 0
for ci,(ks,lam) in enumerate(combos):
    if ci<start or ci>=start+int(sys.argv[2]): continue
    t0=time.time()
    G=[[(i,t) for (i,t) in groups[D[k]] if rows[i][0]==0] for k in ks]; nb=sum(len(g) for g in G); nz=len(ks)
    N=ny+nz+nb
    c=np.zeros(N); c[ny:ny+nz]=lam
    rows_=[];lo=[];hi=[]
    L=lil_matrix((Aa.shape[0]+2+nb+nz,N))
    L[:Aa.shape[0],:ny]=Aa; r=Aa.shape[0]
    lo+= [-np.inf]*Aa.shape[0]; hi+=[0]*Aa.shape[0]
    L[r,0]=1; lo.append(0); hi.append(0); r+=1
    for v_ in range(7): L[r,idx[(v_,)]]=1
    lo.append(1); hi.append(1); r+=1
    bi=ny+nz
    for k,g in enumerate(G):
        start_b=bi
        for (i,t) in g:
            Mi=2*(np.abs(Y[i]).sum())/t*4+1
            L[r,ny+k]=1
            for j in np.nonzero(Y[i])[0]: L[r,j]=-Y[i,j]/t
            L[r,bi]=-Mi
            lo.append(-Mi); hi.append(np.inf); r+=1; bi+=1
        for j in range(start_b,bi): L[r,j]=1
        lo.append(1); hi.append(1); r+=1
    L=csr_matrix(L[:r])
    integ=np.zeros(N); integ[ny+nz:]=1
    lb=np.full(N,-np.inf); ub=np.full(N,np.inf); lb[ny+nz:]=0; ub[ny+nz:]=1; lb[ny:ny+nz]=-1e3; ub[ny:ny+nz]=1e3
    res=milp(c,constraints=LinearConstraint(L,lo,hi),integrality=integ,bounds=Bounds(lb,ub),options={'time_limit':600,'mip_rel_gap':0})
    msg='%d %s lam=%s status=%s val=%s dual=%s %.1fs'%(ci,ks,np.round(lam,3),res.status,res.fun,getattr(res,'mip_dual_bound',None),time.time()-t0)
    out.write(msg+'\n'); out.flush(); print(msg,flush=True)
    if res.fun is not None and res.fun< -1e-6:
        np.save('yA.npy',res.x[:ny]); out.write('NONTIGHT\n'); out.flush(); break
