import random, itertools, sys
sys.setrecursionlimit(10000)
exec(open('/root/w/stg/s.py').read().split('N=int')[0])
def rtree(n,ar):
    # random tree with n internal nodes
    if n==0: return None
    k=random.choice(ar); n-=1
    cuts=sorted(random.randint(0,n) for _ in range(k-1)); parts=[b-a for a,b in zip([0]+cuts,cuts+[n])]
    return tuple(rtree(m,ar) for m in parts)
def check(ints,part,st):
    reg=True;bal=True
    for b in part:
        for x,y in itertools.combinations(b,2):
            pi,ti=ints[x]; ps,ts=ints[y]; k=len(ti)-1
            for j in range(k):
                D=lambda p,tt,jj: down(tt[jj],p+(jj,),st)
                if tuple(sorted(D(pi,ti,j)+D(ps,ts,k)))!=tuple(sorted(D(ps,ts,j)+D(pi,ti,k))): return False,None
    for b in part:
        for x,y in itertools.combinations(b,2):
            pi,ti=ints[x]; ps,ts=ints[y]; k=len(ti)-1
            for j in range(k):
                P=lambda p,tt,jj: poly(tt[jj],p+(jj,),st)
                if +mul(P(pi,ti,j),P(ps,ts,k))!=+mul(P(ps,ts,j),P(pi,ti,k)): return True,False
    return True,True
random.seed(int(sys.argv[1])); cnt=0; nontriv=0
import time; T=time.time()
while time.time()-T<float(sys.argv[2]):
    t=rtree(random.randint(5,11),random.choice([(2,),(2,3),(2,2,3)]))
    ints=internals(t); n=len(ints)
    part=[[i] for i in range(n)]
    def mk(part):
        st={}
        for si,b in enumerate(part):
            for i in b: st[ints[i][0]]=si
        return st
    for _ in range(60):
        a,b=random.sample(range(len(part)),2) if len(part)>1 else (0,0)
        if a==b: break
        if len(ints[part[a][0]][1])!=len(ints[part[b][0]][1]): continue
        new=[p for i,p in enumerate(part) if i not in (a,b)]+[part[a]+part[b]]
        st=mk(new); r,bb=check(ints,new,st)
        if r:
            part=new; nontriv+=1
            if not bb: print('COUNTER',t,part); sys.exit()
    cnt+=1
print('trees',cnt,'merges',nontriv)
