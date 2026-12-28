import itertools,sys
def ev(r,n,m):
    full=(1<<m)-1; S={full}
    for x in r: S|={x&y for y in S}
    v=list(S); A1=sum(m-bin(x).count('1') for x in r); B1=sum(1 for x in v for y in v if x!=y and x&y==x)
    A2=sum(bin(x&~y).count('1')*bin(y&~x).count('1') for x,y in itertools.combinations(r,2)); B2=0
    for x,y in itertools.combinations(v,2):
        if x&y in(x,y): continue
        B2+=sum(z&x&y==z for z in v)*sum(z&(x|y)==(x|y) for z in v)
    return A1,B1,A2,B2
for n in range(1,5):
  for m in range(1,6):
    f=[None,None]
    for r in itertools.combinations(range(1<<m),n):
        if len({tuple(x>>j&1 for x in r) for j in range(m)})<m: continue
        A1,B1,A2,B2=ev(r,n,m)
        if A1>B1 and (not f[0]): f[0]=(A1,B1,[format(x,'0%db'%m)[::-1] for x in r])
        if A2>B2 and (not f[1]): f[1]=(A2,B2,[format(x,'0%db'%m)[::-1] for x in r])
    print(n,m,f,flush=True)
