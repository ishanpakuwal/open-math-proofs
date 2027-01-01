# Path families through H, with EXACT invariance rules (no numerics):
#  rotation of a proper subset U about the centre (vertices stay on the circumcircle; chord AaAb has direction
#   (th_a+th_b)/2 + 90deg, so an angle between chords ab and cd is kept iff |U∩{c,d}| = |U∩{a,b}|; an apex angle
#   at v between b,c is the angle between chords vb, vc: kept iff [b in U] = [c in U]; a distance iff same side);
#  stretch x -> x + t (x.e) e (affine): keeps a distance iff the segment is perpendicular to e, a diagonal angle iff
#   the two lines are parallel at H, an apex angle never (unless both rays perpendicular/ parallel... excluded);
#  translation of a proper subset U along e parallel to a line of H (rule as in trans.py).
import itertools, math
exec(open('meas.py').read())
def par(u,v): return abs(u[0]*v[1]-u[1]*v[0])<1e-9
def perp(u,v): return abs(u[0]*v[0]+u[1]*v[1])<1e-9
masks=[]
for r in range(1,6):
  for U in itertools.combinations(range(6),r):
    if 0 not in U: continue
    U=set(U); m=0
    for i,mm in enumerate(M):
        inn=lambda a:1 if a in U else 0
        if mm[0]=='d': ok=inn(mm[1])==inn(mm[2])
        elif mm[0]=='a': ok=inn(mm[2])==inn(mm[3])
        else: ok=inn(mm[1])+inn(mm[2])==inn(mm[3])+inn(mm[4])
        if ok: m|=1<<i
    masks.append(('rot',m))
for k in range(12):
    e=(math.cos(k*math.pi/12),math.sin(k*math.pi/12)); m=0
    for i,mm in enumerate(M):
        if mm[0]=='d': ok=perp(P[mm[1]]-P[mm[2]],e)
        elif mm[0]=='g': ok=par(P[mm[2]]-P[mm[1]],P[mm[4]]-P[mm[3]])
        else: ok=False
        if ok: m|=1<<i
    masks.append(('stretch',m))
for r in range(1,6):
  for U in itertools.combinations(range(6),r):
    if 0 not in U: continue
    U=set(U)
    for k in range(6):
      e=(math.cos(k*math.pi/6),math.sin(k*math.pi/6))
      lk=lambda a,b:(a in U)==(b in U) or par(P[b]-P[a],e)
      m=0
      for i,mm in enumerate(M):
        if mm[0]=='d': ok=(mm[1] in U)==(mm[2] in U)
        elif mm[0]=='a': ok=lk(mm[1],mm[2]) and lk(mm[1],mm[3])
        else: ok=lk(mm[1],mm[2]) and lk(mm[3],mm[4])
        if ok: m|=1<<i
      masks.append(('trans',m))
import collections, gzip
exact=set(tuple(sorted(map(int,l.split('|')[0].split()))) for l in open('f33.txt'))|{(0,2,10,11,92,109),(0,2,11,14,91,108),(1,2,7,8,88,117)}
c=collections.Counter(); n=0
for l in gzip.open('dep_canon.txt.gz','rt'):
    ids=list(map(int,l.split()[:6])); b=sum(1<<i for i in ids); n+=1
    hit=next((name for name,m in masks if b&m==b),None)
    if hit is None and tuple(sorted(ids)) in exact: hit='exact36'
    c[hit]+=1
print(n,c)
