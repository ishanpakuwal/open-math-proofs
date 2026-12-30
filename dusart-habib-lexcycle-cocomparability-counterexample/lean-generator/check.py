from model import *
import sys
sys.path.insert(0,'..')
def kbeat(k,ks,kt):
    V=verts(k); bad=[]
    for a in V:
      for b in V:
        if kt(a)>=kt(b): continue
        for d in V:
          if kt(d)<kt(a) and ad(k,d,b) and not ad(k,d,a):
            if not any(kt(e)<kt(d) and ad(k,e,a) and not ad(k,e,b) for e in V): bad.append(('c1',a,b,d))
        if all(ad(k,d,a)==ad(k,d,b) for d in V if kt(d)<kt(a)) and not ks(b)<ks(a): bad.append(('tie',a,b))
    return bad
for k in range(3,14):
    K=keys(k)
    for nm,(s,t) in K.items():
        V=verts(k)
        assert sorted(s(v) for v in V)==list(range(4*k+2)) and sorted(t(v) for v in V)==list(range(4*k+2)),(nm,k)
        b=kbeat(k,s,t)
        if b: print(k,nm,b[:3])
print('done')
