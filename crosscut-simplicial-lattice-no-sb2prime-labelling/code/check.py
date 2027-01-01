# Independent check of the 10-element lattice L (names 0,a,b,c,p,q,r,d,e,1).
import itertools
E=['0','a','b','c','p','q','r','d','e','1']
cov={('0','a'),('0','b'),('0','c'),('a','p'),('a','r'),('b','p'),('b','q'),('c','d'),('c','e'),('e','r'),('e','q'),('p','1'),('q','1'),('r','1'),('d','1')}
le={(x,x) for x in E}|set(cov)
ch=True
while ch:
    ch=False
    for (x,y) in list(le):
        for (u,v) in list(le):
            if y==u and (x,v) not in le: le.add((x,v)); ch=True
L=lambda x,y:(x,y) in le
def join(S,base):
    ub=[z for z in E if all(L(s,z) for s in S) and L(base,z)]
    j=[z for z in ub if all(L(z,w) for w in ub)]
    assert len(j)==1; return j[0]
def meet(x,y):
    lb=[z for z in E if L(z,x) and L(z,y)]; m=[z for z in lb if all(L(w,z) for w in lb)]; assert len(m)==1; return m[0]
for x in E:
    for y in E: join([x,y],'0'); meet(x,y)
print('lattice ok; covers recomputed:', {(x,y) for x in E for y in E if x!=y and L(x,y) and not any(z not in(x,y) and L(x,z) and L(z,y) for z in E)}==cov)
# crosscut-simplicial: y is never the join of a proper subset of the atoms of [x,y]
bad=0
for x in E:
    for y in E:
        if x==y or not L(x,y): continue
        at=[z for z in E if (x,z) in cov and L(z,y)]
        for k in range(len(at)):
            for S in itertools.combinations(at,k):
                if join(list(S),x)==y: bad+=1
print('crosscut-simplicial:', bad==0)
# brute force over all labellings with labels 0..14 up to renaming (restricted growth strings)
edges=sorted(cov,key=lambda e:(E.index(e[0]),E.index(e[1])))
def chains(x,t):
    if x==t: return [[]]
    return [[(x,y)]+c for (u,y) in edges if u==x and L(y,t) for c in chains(y,t)]
cons=[]
for x in E:
    A=[y for (u,y) in edges if u==x]
    for k in range(1,len(A)+1):
        for B in itertools.combinations(A,k):
            t=join(list(B),x)
            for c in chains(x,t): cons.append(((x,B,tuple(a for a in A if a not in B)),c))
n=len(edges); idx={e:i for i,e in enumerate(edges)}
found=0
nodes=[0]
def ok(lab,full):
    for x in E:
        A=[y for (u,y) in edges if u==x]
        ls=[lab[idx[(x,y)]] for y in A if idx[(x,y)]<len(lab)]
        if len(set(ls))<len(ls): return False
    for (x,B,Z),c in cons:
        need=[idx[e] for e in c]+[idx[(x,y)] for y in B+Z]
        if max(need)>=len(lab): continue
        cl={lab[idx[e]] for e in c}
        if any(lab[idx[(x,y)]] not in cl for y in B): return False
        if any(lab[idx[(x,z)]] in cl for z in Z): return False
    return True
def rec(lab,m):
    global found
    if found: return
    if not ok(lab,False): return
    nodes[0]+=1
    if len(lab)==n:
        if ok(lab,True): found=1; print('labelling',lab)
        return
    for v in range(m+2):
        rec(lab+[v],max(m,v))
rec([],-1)
print('SB1+SB2prime labelling exists:', bool(found), 'nodes',nodes[0])
