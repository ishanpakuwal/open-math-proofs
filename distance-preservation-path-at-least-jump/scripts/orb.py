import itertools
def cost(a,p): return max(0,3-abs(p[a]-p[(a+1)%3]))
seen=set()
for p in itertools.permutations(range(5),3):
    orb=set()
    for s in range(3):
        q=tuple(p[(i+s)%3] for i in range(3))
        orb.add(q); orb.add(tuple(4-x for x in q))
    key=min(orb)
    if key in seen: continue
    seen.add(key); p=list(key); occ=set(p)
    lay=['.']*5
    for i,x in enumerate(p): lay[x]='ABC'[i]
    for a in range(3):
        c=cost(a,p); best=None
        for v in range(5):
            if v in occ: continue
            q=p[:]; q[a]=v
            if cost(a,q)<c: best=(v,cost(a,q)); break
        if best: print(''.join(lay),' costs',[cost(i,p) for i in range(3)],' move','ABC'[a],'->',best[0],'cost',c,'->',best[1]); break
print(len(seen))
