import itertools, numpy as np, sys
from multiprocessing import Pool
src=open('trop.py').read()
exec(src.split('count=0; sols=[]')[0])
def run(args):
    Z,eps=args
    live=[];choices=[]
    for j,P in enumerate(polys):
        L=[(e,m) for e,m in P if all(not(Z[i] and m[i]) for i in range(6))]
        live.append(L)
        if not L: choices.append(None); continue
        sg=lambda m: np.prod([eps[i]**m[i] for i in range(6)])
        pos=[t for t in L if sg(t[1])>0]; neg=[t for t in L if sg(t[1])<0]
        if not pos or not neg: return (Z,eps,'trivial',0)
        choices.append([(p,q) for p in pos for q in neg])
    order=sorted([j for j in range(7) if choices[j] is not None],key=lambda j:len(choices[j]))
    calls=[0]
    def dfs(k,sel):
        calls[0]+=1
        if not feasible(sel,live): return None
        if k==len(order): return list(sel)
        j=order[k]
        for p,q in choices[j]:
            r=dfs(k+1,sel+[(j,p,q)])
            if r: return r
        return None
    r=dfs(0,[])
    return (Z,eps,'FEASIBLE' if r else 'infeasible',calls[0])
if __name__=='__main__':
    tasks=[(Z,eps) for Z in itertools.product([0,1],repeat=6) for eps in itertools.product([1,-1],repeat=6) if not any(Z[i] and eps[i]==-1 for i in range(6))]
    print(len(tasks),flush=True)
    tot=0;nf=0;nd=0
    with Pool(int(sys.argv[1])) as p:
        for Z,eps,st,c in p.imap_unordered(run,tasks):
            nd+=1; tot+=c
            if st=='FEASIBLE': nf+=1; print("FEASIBLE",Z,eps,flush=True)
            if nd%50==0: print(nd,tot,nf,flush=True)
    print("DONE patterns",nd,"LP calls",tot,"feasible",nf,flush=True)
