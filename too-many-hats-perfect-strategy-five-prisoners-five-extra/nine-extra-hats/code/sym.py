# PSL(2,q)-invariant perfect sets with an extra position symmetry sigma
import sys,itertools
q=int(sys.argv[1]); sigs=[tuple(map(int,a)) for a in sys.argv[2].split(",")]; sig=sigs[0]; sys.argv=[sys.argv[0],str(q),'psl']
src=open('pglf.py').read()
pre,post=src.split("r=s.solve()")
exec(pre)
# representatives for each key
rep={}
for u in us:
    for x in range(q+1):
        for y in range(q+1):
            t=(INF,0,u,x,y)
            if len(set(t))<5: continue
            k=cls(t)
            rep.setdefault(k,t)
assert len(rep)==len(var),(len(rep),len(var))
for sig in sigs:
  for k,t in rep.items():
    t2=tuple(t[sig[i]] for i in range(5))
    k2=cls(t2)
    s.add_clause([-var[k],var[k2]]); s.add_clause([var[k],-var[k2]])
r=s.solve(); print('q',q,'sigma',sigs,'SAT' if r else 'UNSAT',flush=True)
if r:
    m=set(l for l in s.get_model() if l>0); sol=sorted(k for k,l in var.items() if l in m); print(sol)
    open(f'sol_sym_{q}_{"_".join("".join(map(str,g)) for g in sigs)}.txt','w').write(repr(sol))
