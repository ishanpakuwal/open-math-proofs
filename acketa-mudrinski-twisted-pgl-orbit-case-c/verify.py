"""Acketa–Mudrinski, CMUC 37 (1996), Open problem 1 / Lemma 4 Case (c).
Independent check: builds GF(q^2), PGL(2,q^2) acting on PG(1,q^2) (points x in GF(q^2) and oo),
the subgroups PSL (square determinant) and TW (square-determinant Mobius maps together with
x -> (a x^q + b)/(c x^q + d) with non-square determinant), and prints orbit sizes of X.
Case (c) means PSL(X) = TW(X) != PGL(X); then PGL(X) is the union of two TW-orbits."""
import itertools, sys
def run(q, t2, X):
    Q=q*q
    # element a + b t (t^2 = t2, a non-square mod q) encoded as (a,b)
    F=[(a,b) for b in range(q) for a in range(q)]
    def ad(x,y): return ((x[0]+y[0])%q,(x[1]+y[1])%q)
    def mu(x,y): return ((x[0]*y[0]+t2*x[1]*y[1])%q,(x[0]*y[1]+x[1]*y[0])%q)
    def ng(x): return ((-x[0])%q,(-x[1])%q)
    Z=(0,0); O=(1,0)
    inv={x:y for x in F for y in F if x!=Z and mu(x,y)==O}
    def fr(x): return (x[0],(-x[1])%q)
    sq={mu(x,x) for x in F if x!=Z}
    INF='oo'
    def act(M,s,x):
        a,b,c,d=M
        y=x if x==INF or not s else fr(x)
        if y==INF: return INF if c==Z else mu(a,inv[c])
        den=ad(mu(c,y),d)
        return INF if den==Z else mu(ad(mu(a,y),b),inv[den])
    G=[]
    for M in itertools.product(F,repeat=4):
        a,b,c,d=M
        det=ad(mu(a,d),ng(mu(b,c)))
        if det==Z: continue
        if next(v for v in M if v!=Z)!=O: continue
        G.append((M,det in sq))
    X=frozenset(X)
    def orb(pred):
        return {frozenset(act(M,s,x) for x in X) for (M,issq) in G for s in (0,1) if pred(issq,s)}
    PSL=orb(lambda e,s: e and s==0); PGL=orb(lambda e,s: s==0)
    TW=orb(lambda e,s: (e and s==0) or ((not e) and s==1))
    print(f'q={q} |X|={len(X)}: |PSL(X)|={len(PSL)} |PGL(X)|={len(PGL)} |TW(X)|={len(TW)}',
          'Case (c):', PSL==TW and PGL!=PSL)
    Y=next(iter(PGL-PSL))
    Xs=X; X=Y
    TWY=orb(lambda e,s: (e and s==0) or ((not e) and s==1)); X=Xs
    print('  PGL(X) = TW(X) disjoint-union TW(Y):', PGL==(TW|TWY) and not (TW&TWY))
# q=3: GF(9)=GF(3)(i), i^2=-1. X = {2, i, 2+i, 1+2i, 2+2i}
run(3, 2, [(2,0),(0,1),(2,1),(1,2),(2,2)])
# q=5: GF(25)=GF(5)(t), t^2=2. X from the search (codes a+5b, 25=oo)
codes=[0,2,3,4,7,8,11,14,25]
run(5, 2, [ 'oo' if c==25 else (c%5,c//5) for c in codes])
