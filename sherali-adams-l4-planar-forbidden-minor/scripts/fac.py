import itertools, subprocess, numpy as np, fractions, sys, os, tempfile
from sa import build
from scipy.optimize import linprog
def points(n,E):
    P=[]
    for x in itertools.product([0,1],repeat=n):
        P.append(list(x)+[x[i]*x[j] for i,j in E])
    return P
def facets(n,E):
    P=points(n,E); d=len(P[0])
    s="V\nbegin\n%d %d rational\n"%(len(P),d+1)+"\n".join("1 "+" ".join(map(str,p)) for p in P)+"\nend\n"
    f=tempfile.NamedTemporaryFile('w',suffix='.ext',delete=False); f.write(s); f.close()
    out=subprocess.run(['lrs',f.name],capture_output=True,text=True,timeout=3000).stdout
    os.unlink(f.name)
    H=[];on=False
    for line in out.splitlines():
        if line.startswith('begin'): on=True; continue
        if line.startswith('end'): break
        if on and line.strip() and not line.startswith('*****'):
            t=line.split()
            if len(t)==d+1:
                H.append([fractions.Fraction(v) for v in t])
    return H  # b + a.y >= 0
def lpmax(n,E,a,M):
    subs,idx,A=M
    c=np.zeros(len(subs))
    for i in range(n): c[idx[(i,)]]=-float(a[i])
    for k,(i,j) in enumerate(E): c[idx[(i,j)]]=-float(a[n+k])
    beq=np.zeros((1,len(subs))); beq[0,0]=1
    r=linprog(c,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=beq,b_eq=[1],bounds=[(None,None)]*len(subs),method='highs')
    return -r.fun
def tight(n,E,verbose=False):
    H=facets(n,E); M=build(n,4); bad=[]
    for h in H:
        b=h[0]; a=h[1:]
        # facet: b + a.y >= 0  -> max (-a).y <= b
        v=lpmax(n,E,[-x for x in a],M)
        if v>float(b)+1e-7: bad.append((h,v))
    if verbose: print('facets',len(H),'violated',len(bad))
    return len(H),bad
if __name__=='__main__':
    octa=[e for e in itertools.combinations(range(6),2) if e not in [(0,1),(2,3),(4,5)]]
    print(tight(6,octa,True)[0])
    K5=list(itertools.combinations(range(5),2)); print(len(tight(5,K5,True)[1]))
