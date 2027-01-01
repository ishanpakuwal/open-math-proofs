# usage: stream.py graph6 tag ; streams lrs facets of M(G) and LP-checks each against L4
import sys, subprocess, itertools, numpy as np, networkx as nx, time
from sa import build
from scipy.optimize import linprog
g6,tag=sys.argv[1],sys.argv[2]
Gx=nx.from_graph6_bytes(g6.encode()); n=Gx.number_of_nodes(); E=sorted(tuple(sorted(e)) for e in Gx.edges())
P=[list(x)+[x[i]*x[j] for i,j in E] for x in itertools.product([0,1],repeat=n)]; d=len(P[0])
fn='/root/w/rmw/%s.ext'%tag
open(fn,'w').write("V\nbegin\n%d %d rational\n"%(len(P),d+1)+"\n".join("1 "+" ".join(map(str,p)) for p in P)+"\nend\n")
subs,idx,A=build(n,4)
beq=np.zeros((1,len(subs))); beq[0,0]=1
cols=[idx[(i,)] for i in range(n)]+[idx[e] for e in E]
from fractions import Fraction
pr=subprocess.Popen(['lrs',fn],stdout=subprocess.PIPE,text=True,bufsize=1)
on=False; cnt=0; t0=time.time(); seen=set()
log=open('/root/w/rmw/%s.log'%tag,'w')
for line in pr.stdout:
    if line.startswith('begin'): on=True; continue
    if line.startswith('end'): break
    if not on or line.startswith('*'): continue
    t=line.split()
    if len(t)!=d+1: continue
    if t[0]=='0' and False: pass
    b=Fraction(t[0]); a=[Fraction(x) for x in t[1:]]
    c=np.zeros(len(subs))
    for k,col in enumerate(cols): c[col]=float(a[k])   # minimize a.y ; facet says b + a.y >= 0
    r=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=beq,b_eq=[1],bounds=[(None,None)]*len(subs),method='highs')
    cnt+=1
    if r.fun < -float(b)-1e-7:
        log.write('VIOLATED %s %s val=%r\n'%(t[0],' '.join(t[1:]),r.fun)); log.flush()
        print(tag,'VIOLATED after',cnt,flush=True); pr.kill(); sys.exit(0)
    if cnt%20000==0: log.write('%d %.0f\n'%(cnt,time.time()-t0)); log.flush()
print(tag,'TIGHT facets',cnt,time.time()-t0,flush=True)
