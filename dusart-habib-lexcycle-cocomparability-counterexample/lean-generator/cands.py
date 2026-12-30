from model import *
import itertools, json
IDX=['i','pr i','nx i','l','pr l','nx l','j','pr j','nx j','0','1','2','k-1','k-2','k-3','pr (pr i)','nx (nx i)','pr (pr l)','nx (nx l)']
def ev(k,e,i,l,j):
    env={'i':i,'l':l,'j':j,'k':k}
    if e.startswith('pr ('): return pr(k,ev(k,e[4:-1],i,l,j))
    if e.startswith('nx ('): return nx(k,ev(k,e[4:-1],i,l,j))
    if e.startswith('pr '): return pr(k,env[e[3:]])
    if e.startswith('nx '): return nx(k,env[e[3:]])
    return eval(e,{},env)
CANDS=[(c,e) for c in 'ABCD' for e in IDX]+[('f','0'),('g','0')]
def mk(k,c,e,i,l,j):
    if c in 'fg': return (c,0)
    x=ev(k,e,i,l,j)
    if not (0<=x<k): return None
    return (c,x)
def uses(e,ca,cb,cd):
    if 'i' in e and ca in 'fg': return False
    if 'l' in e and cb in 'fg': return False
    if 'j' in e and (cd is None or cd in 'fg'): return False
    return True
def inst(k,c,n):
    return [(c,x) for x in range(k)] if c in 'ABCD' else [(c,0)]
res={}
KS=range(3,14)
for nm in ['C1e','C2e','C1o','C2o']:
  for ca in CL:
    for cb in CL:
      # clause 1
      for cd in CL:
        need=[]
        for k in KS:
          ks,kt=keys(k)[nm]
          for a in inst(k,ca,0):
            for b in inst(k,cb,0):
              if kt(a)>=kt(b) or a==b: continue
              for d in inst(k,cd,0):
                if kt(d)<kt(a) and ad(k,d,b) and not ad(k,d,a):
                  ok=set()
                  for ci,(c,e) in enumerate(CANDS):
                    if not uses(e,ca,cb,cd): continue
                    w=mk(k,c,e,a[1],b[1],d[1])
                    if w and kt(w)<kt(d) and ad(k,w,a) and not ad(k,w,b): ok.add(ci)
                  need.append(ok)
        if need:
          # greedy cover
          chosen=[]; rem=need
          while rem:
            if any(not s for s in rem): chosen=None; break
            cnt={}
            for s in rem:
              for c in s: cnt[c]=cnt.get(c,0)+1
            best=max(cnt,key=lambda c:(cnt[c],-c)); chosen.append(best); rem=[s for s in rem if best not in s]
          res[(nm,ca,cb,cd)]=None if chosen is None else [CANDS[c] for c in chosen]
      # tie
      need=[]
      for k in KS:
        ks,kt=keys(k)[nm]
        for a in inst(k,ca,0):
          for b in inst(k,cb,0):
            if kt(a)>=kt(b) or a==b: continue
            if ks(b)<ks(a): continue
            ok=set()
            for ci,(c,e) in enumerate(CANDS):
              if not uses(e,ca,cb,None): continue
              w=mk(k,c,e,a[1],b[1],0)
              if w and kt(w)<kt(a) and ad(k,w,a)!=ad(k,w,b): ok.add(ci)
            need.append(ok)
      if need:
          chosen=[]; rem=need
          while rem:
            if any(not s for s in rem): chosen=None; break
            cnt={}
            for s in rem:
              for c in s: cnt[c]=cnt.get(c,0)+1
            best=max(cnt,key=lambda c:(cnt[c],-c)); chosen.append(best); rem=[s for s in rem if best not in s]
          res[(nm,ca,cb,'tie')]=None if chosen is None else [CANDS[c] for c in chosen]
bad=[k for k,v in res.items() if v is None]
print(len(res),'bad',bad)
for k,v in res.items(): print(k,v)
json.dump({'|'.join(k):v for k,v in res.items()},open('cands.json','w'))
