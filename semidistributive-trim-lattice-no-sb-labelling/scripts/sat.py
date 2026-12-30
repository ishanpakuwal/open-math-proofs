import random, itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk import lattice_from_closure, randfam
def msd(n,le,meet,join):
    return all(not(meet[a][b]==meet[a][c] and meet[a][join[b][c]]!=meet[a][b]) for a in range(n) for b in range(n) for c in range(n))
def sb_exists(n,le,meet,join,K):
    cov=[[i!=j and le[i][j] and not any(k!=i and k!=j and le[i][k] and le[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    edges=[(i,j) for i in range(n) for j in range(n) if cov[i][j]]
    eid={e:t for t,e in enumerate(edges)}
    top=[0]
    def nv(): top[0]+=1; return top[0]
    X={(e,c):nv() for e in range(len(edges)) for c in range(K)}
    cl=[]
    for e in range(len(edges)):
        cl.append([X[e,c] for c in range(K)])
        for c in range(K):
            for d in range(c+1,K): cl.append([-X[e,c],-X[e,d]])
    EQ={}
    def eq(e,f):
        if e==f: return None
        k=(min(e,f),max(e,f))
        if k in EQ: return EQ[k]
        v=nv(); EQ[k]=v
        # v <-> OR_c (x_ec & x_fc)
        for c in range(K):
            cl.append([-X[e,c],-X[f,c],v])
            cl.append([-v,-X[e,c],X[f,c]])
        return v
    for u in range(n):
        ups=[y for y in range(n) if cov[u][y]]
        for v,w in itertools.combinations(ups,2):
            ev,ew=eid[(u,v)],eid[(u,w)]
            q=eq(ev,ew); cl.append([-q])
            t=join[v][w]
            I=[z for z in range(n) if le[u][z] and le[z][t]]
            IE=[eid[(a,b)] for a in I for b in I if cov[a][b]]
            for f in IE:
                if f in (ev,ew): continue
                cl.append([eq(f,ev),eq(f,ew)])
            for role in (ev,ew):
                r={z:nv() for z in I}
                cl.append([r[u]])
                for a in I:
                    for b in I:
                        if cov[a][b]:
                            f=eid[(a,b)]
                            if f==role: continue
                            q=eq(f,role)
                            cl.append([-r[a],q,r[b]])
                cl.append([-r[t]])
    s=Cadical153(bootstrap_with=cl)
    return s.solve(), len(edges)
if __name__=='__main__':
    random.seed(int(sys.argv[1])); stats={}
    seen=set()
    for t in range(int(sys.argv[2])):
        g=random.randint(3,7); fam=randfam(g,random.randint(2,12))
        if len(fam)>int(sys.argv[3]): continue
        L=lattice_from_closure(fam)
        if not msd(*L): stats['notmsd']=stats.get('notmsd',0)+1; continue
        n=L[0]
        ok,ne=sb_exists(*L,K=min(ne_ if (ne_:=sum(1 for i in range(n) for j in range(n) if L[1][i][j] and i!=j)) else 1,n))
        stats[ok]=stats.get(ok,0)+1
        if not ok:
            ok2,_=sb_exists(*L,K=ne)
            print('UNSAT K=n; with K=edges:',ok2,n,sorted(map(sorted,fam)))
            if not ok2: break
    print(stats)
