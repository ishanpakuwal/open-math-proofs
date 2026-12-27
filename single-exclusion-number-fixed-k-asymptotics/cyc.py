import itertools,random,sys
def spans(n,tr):
    # every pair's closure is everything
    inc={}
    for t in tr:
        for a,b in itertools.combinations(t,2):
            c=(set(t)-{a,b}).pop(); inc.setdefault((min(a,b),max(a,b)),[]).append(c)
    for a,b in itertools.combinations(range(n),2):
        C={a,b}; st=[(a,b)]
        # closure: repeatedly add third points
        changed=True
        while changed:
            changed=False
            for x,y in itertools.combinations(sorted(C),2):
                for z in inc.get((x,y),[]):
                    if z not in C: C.add(z); changed=True
        if len(C)<n: return False
    return True
def ok_count(n,tr):
    return len(tr)
def diamonds_from(n,bases):
    tr=set()
    for (a,b,c,d) in bases:  # diamond edges ab double, triangles abc, abd
        for s in range(n):
            tr.add(tuple(sorted(((a+s)%n,(b+s)%n,(c+s)%n))))
            tr.add(tuple(sorted(((a+s)%n,(b+s)%n,(d+s)%n))))
    return tr
def diffs(D):
    a,b,c,d=D
    return [min((x-y)%n0,(y-x)%n0) for x,y in [(a,b),(a,c),(b,c),(a,d),(b,d)]]
if __name__=="__main__":
 for n in map(int,sys.argv[1:]):
     n0=n; t=(n-1)//10; found=0
     random.seed(1)
     for it in range(200000):
         bases=[]; used=set(); good=True
         for j in range(t):
             D=(0,)+tuple(random.sample(range(1,n),3))
             ds=diffs(D)
             if len(set(ds))<5 or used&set(ds): good=False;break
             used|=set(ds); bases.append(D)
         if not good: continue
         tr=diamonds_from(n,bases)
         if len(tr)!=n*(n-1)//5: continue
         if spans(n,tr):
             print(n,'spanning cyclic diamond system',bases,len(tr),flush=True); found=1;break
     if not found: print(n,'none found')
