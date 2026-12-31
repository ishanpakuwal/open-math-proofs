import pickle, numpy as np
from scipy.optimize import linprog
P,C,posmask,posidx,negi,cands=pickle.load(open('cands.pkl','rb'))
names=['u','W','c1','p','b2','c2','q','r','sg','g1','t','ta','g2']
Pp=P[posmask].astype(float)
# for each negative monomial m: find weight w with w.m > max_{pos} w.pos  (strict separation) -> LP: maximize s: w.m - w.pos >= s, |w|<=1
from scipy.spatial import ConvexHull
res=[]
for i in negi[:]:
    m=P[i].astype(float)
    # LP: variables w (13), s ; maximize s s.t. (pos - m).w + s <= 0 ; -1<=w<=1
    # too many constraints (4.5M) -> use only positive monomials that are extreme candidates? do cutting plane
    act=np.random.default_rng(0).choice(len(Pp),2000,replace=False)
    while True:
        A=np.hstack([Pp[act]-m, np.ones((len(act),1))])
        r=linprog(np.r_[np.zeros(13),-1],A_ub=A,b_ub=np.zeros(len(act)),bounds=[(-1,1)]*13+[(None,1)],method='highs')
        w=r.x[:13]; s=r.x[13]
        viol=(Pp-m)@w + s
        bad=np.where(viol>1e-9)[0]
        if len(bad)==0: break
        act=np.r_[act,bad[np.argsort(-viol[bad])[:500]]]
    res.append((i,s,w))
    if s>1e-9: print('SEPARATED',dict(zip(names,P[i])),C[i],np.round(w,3),s,flush=True)
print('max s',max(r[1] for r in res))
pickle.dump(res,open('vert.pkl','wb'))
