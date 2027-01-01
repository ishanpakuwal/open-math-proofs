import itertools
E=[(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,3),(1,5),(1,6),(1,7),(1,8),(1,9),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,4),(3,6),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,7),(6,9)]
adj=[[0]*10 for _ in range(10)]
for a,b in E: adj[a][b]=adj[b][a]=1
def gen(n,c):
    if n==0:
        if all(x==0 for x in c): yield []
        return
    for s in range(4):
        if c[s]>0:
            c2=list(c); c2[s]-=1
            for r in gen(n-1,c2): yield [s]+r
def cnt(p,x,gone,ty,d): return sum(1 for w in range(10) if adj[x][w] and w!=gone and p[w]!=0 and abs(p[w]-ty)==d)
def cert(a0,a1,a2,b0,b1,b2):
    P=a0+a1+a2;Q=b0+b1+b2
    if Q==0: return False
    if P==0: return b0+b1>0
    c0=b0*P-a0*Q;c1=b1*P-a1*Q;c2=b2*P-a2*Q
    return 2*c0+c1>=0 and c0+c1>=0 and c0+c1+c2>=0 and not(c0==0 and c1==0)
W=[]
for p in gen(10,[4,2,2,2]):
    found=None
    for v in range(10):
        if p[v]==0: continue
        for u in range(10):
            if p[u]!=0: continue
            if cert(*(cnt(p,v,v,p[v],d) for d in range(3)),*(cnt(p,u,v,p[v],d) for d in range(3))): found=(v,u);break
        if found: break
    assert found; W.append(found)
print(len(W))
with open('W.lean','w') as f:
    f.write('namespace TolSG\n\n/-- Witness jumps, one per placement, in the order of `gen 10 4 2 2 2`. -/\ndef wit : List (Fin 10 × Fin 10) := [\n')
    f.write(',\n'.join(','.join(f'({v},{u})' for v,u in W[i:i+20]) for i in range(0,len(W),20)))
    f.write(']\n\nend TolSG\n')
