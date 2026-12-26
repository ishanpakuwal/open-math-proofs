import itertools,sys,bisect
def lis(p):
    t=[]
    for x in p:
        i=bisect.bisect_left(t,x)
        if i==len(t): t.append(x)
        else: t[i]=x
    return len(t)
def lds(p): return lis([-x for x in p])
def avoid(p,k,l): return lis(p)<k and lds(p)<l
def red(s):
    o=sorted(s); r={v:i for i,v in enumerate(o)}; return tuple(r[v] for v in s)
def insert(p,pos,val):  # val in 0..n meaning new element has rank val (half-integers)
    q=[x if x<val else x+1 for x in p]
    return tuple(q[:pos]+[val]+q[pos:])
def quadro(p,k,l):
    if not avoid(p,k,l): return False
    n=len(p)
    for v in range(n+1):
        if avoid(insert(p,n,v),k,l): return False
        if avoid(insert(p,0,v),k,l): return False
    for pos in range(n+1):
        if avoid(insert(p,pos,n),k,l): return False
        if avoid(insert(p,pos,0),k,l): return False
    return True
k,l=int(sys.argv[1]),int(sys.argv[2])
N=(k-1)*(l-1)
# build quadrocrucial perms by growing: every quadro perm arises? not nec. Brute force all perms up to N if small
from collections import Counter
for n in range(k+2*l-5, min(N, int(sys.argv[3]) if len(sys.argv)>3 else N)+1):
    Q=[p for p in itertools.permutations(range(n)) if quadro(p,k,l)]
    nonext=[]
    for p in Q:
        ext=False
        for pos in range(n+1):
            for v in range(n+1):
                if quadro(insert(p,pos,v),k,l): ext=True;break
            if ext:break
        if not ext: nonext.append(p)
    print(n,len(Q),"nonextendable",len(nonext),[tuple(x+1 for x in p) for p in nonext[:5]],flush=True)
