import sys
src=open('sb.py').read().split('cnt=[0,0,0]')[0]; exec(src)
c=[0,0,0]
for line in sys.stdin:
    n,A=dec_d6(line); Lt=lattice(n,A)
    if Lt is None: continue
    N,le,J=Lt
    M=[[None]*N for _ in range(N)]
    for a in range(N):
        for b in range(N):
            lb=[x for x in range(N) if le[x][a] and le[x][b]]
            M[a][b]=[x for x in lb if all(le[d][x] for d in lb)][0]
    if not all(M[x][y]!=M[x][z] or M[x][J[y][z]]==M[x][y] for x in range(N) for y in range(N) for z in range(N)): continue
    c[0]+=1
    lt=lambda a,b: le[a][b] and a!=b
    cov=[[b for b in range(N) if lt(a,b) and not any(lt(a,q) and lt(q,b) for q in range(N))] for a in range(N)]
    def kap(x,y):
        S=[m for m in range(N) if le[x][m] and not le[y][m]]
        mx=[m for m in S if all(le[s][m] for s in S)]
        assert len(mx)==1; return mx[0]
    lab={(x,y):kap(x,y) for x in range(N) for y in cov[x]}
    bad=False
    for x in range(N):
        C=cov[x]
        if len(set(lab[(x,y)] for y in C))<len(C): bad='SB1'
        for r in range(1,len(C)+1):
            for B in itertools.combinations(C,r):
                t=B[0]
                for y in B[1:]: t=J[t][y]
                for ch in chains(cov,le,x,t):
                    ls={lab[(ch[i],ch[i+1])] for i in range(len(ch)-1)}
                    if any(lab[(x,y)] not in ls for y in B): bad='contain'
                    if any(lab[(x,z)] in ls for z in C if z not in B): bad='avoid'
    if bad: c[1]+=1; print('BAD',bad,line.strip(),flush=True)
print('meetSD',c[0],'bad',c[1])
