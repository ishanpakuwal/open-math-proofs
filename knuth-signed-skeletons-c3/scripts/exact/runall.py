import sys,itertools,time; sys.path.insert(0,'.')
from drive import *
from multiprocessing import Pool
def load(fn): return [eval(l.strip()) for l in open(fn) if l.strip().startswith('[[')]
S12=load('../surv12.txt'); S10=load('../surv10n.txt')
def adjpairs(s):
    E=[set(frozenset((c[i],c[(i+1)%len(c)])) for i in range(len(c))) for c in s]
    return [(i,j) for i,j in itertools.combinations(range(len(s)),2) if not E[i]&E[j]]
# tasks: (name, faces, nplanes, planemap, groups)
T=[]
for k,s in enumerate(S12): T.append((f"12-{k} six planes",s,6,list(range(6)),None))
for k,s in enumerate(S12):
    for (i,j) in adjpairs(s):
        others=[f for f in range(6) if f not in (i,j)]
        pm=[0]*6; pm[i]=pm[j]=0
        for t,f in enumerate(others): pm[f]=t+1
        T.append((f"12-{k} faces {i},{j} coplanar, separate",s,5,pm,[[f] for f in range(6)]))
        g=[[i,j]]+[[f] for f in others]
        T.append((f"12-{k} faces {i},{j} one face with hole",s,5,pm,g))
for k,s in enumerate(S10): T.append((f"10-RP2-{k}",s,6,list(range(6)),None))
def one(arg):
    ti,ci,inf,order=arg
    name,s,npl,pm,g=T[ti]
    P=planes_for(CL[ci],inf,order)
    return ti if embedded(s,[P[pm[f]] for f in range(len(s))],g) else None
def gen():
    for ti,(name,s,npl,pm,g) in enumerate(T):
        for ci,inf,order in cases(npl): yield (ti,ci,inf,order)
if __name__=="__main__":
    t=time.time(); hits={}; cnt={}
    with Pool(4) as p:
        for arg,r in zip(gen(),p.imap(one,gen(),chunksize=500)):
            cnt[arg[0]]=cnt.get(arg[0],0)+1
            if r is not None: hits.setdefault(r,[]).append(arg[1:])
    for ti,(name,*_) in enumerate(T): print(name,"cases",cnt.get(ti,0),"embedded",len(hits.get(ti,[])), hits.get(ti,[])[:2])
    print("time",time.time()-t)
