import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from d import diam
from math import gcd
from fractions import Fraction as F
import json
out={}
for r in range(1,7):
  data={}
  for s in range(r+1,8*r+12):
    if gcd(r+s,s-r)!=1: continue
    data[s]=diam(r,s,r+s,2*s)
  out[r]=data
  cl={}
  for s,v in data.items(): cl.setdefault(s%(2*r),[]).append((s,v))
  for c,L in sorted(cl.items()):
    L=L[-3:]
    if len(L)>=2:
      sl=[F(L[i+1][1]-L[i][1],L[i+1][0]-L[i][0]) for i in range(len(L)-1)]
      print(r,c,L,[str(x) for x in sl],flush=True)
json.dump(out,open('diam.json','w'))
