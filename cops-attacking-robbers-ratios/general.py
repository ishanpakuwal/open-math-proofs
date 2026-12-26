import itertools, sys
def construct(k,j,q):
    # H: incidence graph of TD(q,q) restricted to edge colours < k
    Hadj={}; Hcol={}
    def hv(x): Hadj.setdefault(x,set())
    for i in range(q):
        for a in range(q):
            for y in range(q):
                x=(a-i*y)%q; c=(i+y)%q
                if c<k:
                    P=('p',i,a); Bk=('b',x,y)
                    hv(P); hv(Bk); Hadj[P].add(Bk); Hadj[Bk].add(P); Hcol[frozenset((P,Bk))]=c
    Hedges=list(Hcol)
    # TD(k,q): blocks (x,y), point of colour i = x+i*y
    blocks=[(x,y) for x in range(q) for y in range(q)]
    def pt(B,i): return (i,(B[0]+i*B[1])%q)
    adj={}
    def add(u,v): adj.setdefault(u,set()).add(v); adj.setdefault(v,set()).add(u)
    for B in blocks:
        for e in Hedges:
            a,b=tuple(e); add(('H',B,a),('H',B,b))
        for a in Hadj: add(('G',B,a),('H',B,a)); add(('G',B,a),('hub',))
    for i in range(j):
        for aidx in range(q):
            p=(i,aidx); bl=[B for B in blocks if pt(B,i)==p]
            for e in Hedges:
                if Hcol[e]!=i: continue
                m=('M',p,e); a,b=tuple(e)
                for B in bl: add(m,('H',B,a)); add(m,('H',B,b))
                add(m,('S',i))
    return adj,Hadj,Hcol,blocks,pt
def check(k,j,q):
    adj,Hadj,Hcol,blocks,pt=construct(k,j,q)
    V=list(adj); N=lambda v: adj[v]; Nc=lambda v: adj[v]|{v}
    # C4-free: any two distinct vertices have <=1 common neighbour
    for u in V:
        cnt={}
        for w in adj[u]:
            for z in adj[w]:
                if z!=u: cnt[z]=cnt.get(z,0)+1
        assert max(cnt.values(),default=0)<=1, ('C4',u)
    Hs=[v for v in V if v[0]=='H']; Ms=[v for v in V if v[0]=='M']; Ss=[v for v in V if v[0]=='S']
    Gp=set(Hs)|set(Ms)|set(Ss)
    mindeg=min(len(adj[v]&Gp) for v in Gp)
    assert mindeg>=k+j, mindeg
    dom=max(len(Nc(v)&set(Hs)) for v in V)
    assert (k+j-1)*dom < len(Hs)
    # classical lower bound ingredient: for r in H*, any y != r covers <=1 vertex of N_H(r)
    for r in Hs:
        NH={w for w in adj[r] if w[0]=='H'}
        assert len(NH)==k
        for y in V:
            if y!=r: assert len(Nc(y)&NH)<=1
    # upper-bound strategies
    def mid_at(v,i):
        B=v[1]; a=v[2]
        e=[e for e in Hcol if a in e and Hcol[e]==i][0]
        return ('M',pt(B,i),e), ('H',B,[x for x in e if x!=a][0])
    for attack in (False,True):
        mult=2 if attack else 1
        start=[('S',i)]*mult*j if False else sum([[('S',i)]*mult for i in range(j)],[])+[('hub',)]*(k-j)
        assert len(start)==(k+j if attack else k)
        dominated=set().union(*[Nc(s) for s in start])
        for v in V:
            if v in dominated: continue
            assert v[0]=='H', v
            # cops move
            pos=[]
            for i in range(j):
                m,u=mid_at(v,i); pos+= [m]*mult
            for i in range(j,k):
                m,u=mid_at(v,i) if False else (None,None)
                a=v[2]; e=[e for e in Hcol if a in e and Hcol[e]==i][0]; u=('H',v[1],[x for x in e if x!=a][0])
                pos.append(('G',v[1],u[2]))
            for s,p in zip(start,pos): assert p in Nc(s)
            # robber options from v
            for x in Nc(v):
                cnt=pos.count(x)
                if cnt>0:
                    if not attack: continue   # moving onto cop = capture
                    assert cnt>=2, ('lone cop attackable',x)
                    continue
                if any(x in Nc(p) for p in pos): continue  # captured next turn
                # only escape should be g(v)
                assert x==('G',v[1],v[2]), ('escape',x)
                # response: cops at mid of colour 0 move to v
                m0,_=mid_at(v,0)
                pos2=[v if p==m0 else p for p in pos]
                for y in Nc(x):
                    c2=pos2.count(y)
                    if c2>0:
                        if attack: assert c2>=2
                        continue
                    assert any(y in Nc(p) for p in pos2), ('escape2',y)
    return len(V)
if __name__=="__main__":
  for k,j,q in [(2,1,2),(2,1,3),(3,1,3),(3,2,3),(4,1,5),(4,2,5),(4,3,5),(5,2,5),(5,4,5),(6,3,7)]:
      print(k,j,q,'n =',check(k,j,q),'OK')
