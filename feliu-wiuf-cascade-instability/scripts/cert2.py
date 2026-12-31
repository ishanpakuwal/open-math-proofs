import pickle, numpy as np, collections, time
names,dd=pickle.load(open('d5.pkl','rb'))
keys=list(dd.keys()); P=np.array(keys,dtype=np.int64); C=np.array([dd[k] for k in keys],dtype=np.int64)
B=64; w=B**np.arange(13,dtype=np.int64)[::-1]
K=P@w
posmask=C>0
Kp=K[posmask]; Pp=P[posmask]; Cp=C[posmask]
order=np.argsort(Kp); Kps=Kp[order]
negi=np.where(C<0)[0]
cands={}
t0=time.time()
for i in negi:
    m=P[i]; k=K[i]
    box=np.all(Pp<=2*m,axis=1)
    idx=np.where(box)[0]
    K2=2*k-Kp[idx]
    pos_=np.searchsorted(Kps,K2); pos_=np.minimum(pos_,len(Kps)-1)
    hit=Kps[pos_]==K2
    j1=idx[hit]; j2=order[pos_[hit]]
    L=[(a,b) for a,b in zip(j1,j2) if a<b]
    cands[i]=L
print(time.time()-t0, sorted(collections.Counter(min(len(v),20) for v in cands.values()).items()))
pickle.dump((P,C,posmask,np.where(posmask)[0],negi,cands),open('cands.pkl','wb'))
