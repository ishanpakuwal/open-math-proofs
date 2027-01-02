import itertools
from collections import Counter
pc=lambda z: bin(z).count('1')
E=[x for x in range(1,64) if pc(x)%2==0]
res={}
for rest in itertools.combinations(E,8):
  C=(0,)+rest
  d0=Counter(pc(x) for x in C)
  if any(Counter(pc(v^x) for x in C)!=d0 for v in rest): continue
  key=tuple(sorted(d0.items()))
  tri=Counter(tuple(sorted((pc(a^b),pc(a^c),pc(b^c)))) for a,b,c in itertools.combinations(C,3))
  per=[Counter((pc(v^x),pc(v^y),pc(x^y)) for x in C for y in C) for v in C]
  s=all(p==per[0] for p in per)
  res.setdefault(key,{}).setdefault(tuple(sorted(tri.items())),[0,0,C])
  res[key][tuple(sorted(tri.items()))][0 if s else 1]+=1
for k,v in res.items():
  print(k)
  for t,(a,b,C) in v.items(): print('   tri',t,'SDI',a,'notSDI',b,'ex',C)
