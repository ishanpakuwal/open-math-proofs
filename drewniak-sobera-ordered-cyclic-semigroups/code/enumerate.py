import sys
def red(e,k,d):  # reduce exponent
    return e if e<k else k+(e-k)%d
def closure(R,k,d):
    R=set(R); changed=True
    while changed:
        changed=False
        new=set()
        for (x,y) in R:
            a,b=red(x+1,k,d),red(y+1,k,d)
            if a!=b: new.add((a,b))
        for (x,y) in R:
            for (u,v) in R:
                if y==u and x!=v: new.add((x,v))
        if not new<=R: R|=new; changed=True
    return frozenset(R)
def ok(R):
    return all((y,x) not in R for (x,y) in R)
def enum(k,d):
    N=k+d-1
    cand=[(n,m) for n in range(1,k) for m in range(n+1,N+1) if (m-n)%d==0]
    seen={frozenset()}; stack=[frozenset()]
    while stack:
        R=stack.pop()
        for p in cand:
            if p in R: continue
            S=closure(R|{p},k,d)
            if ok(S) and S not in seen: seen.add(S); stack.append(S)
    return seen
for k in range(2,int(sys.argv[1])+1):
    for d in range(1,int(sys.argv[2])+1):
        orders=enum(k,d); got={}
        for R in orders:
            if not R: continue
            c=min(x for x,_ in R); p=len(R); got.setdefault(c,set()).add(p)
        for c in range(1,k):
            a,b=divmod(k-c,d); lo=k-c; hi=k-c+a*(a-1)*d//2+a*b
            want=set(range(lo,hi+1)); have=got.get(c,set())
            if want!=have: print('k',k,'d',d,'c',c,'range',(lo,hi),'missing',sorted(want-have),'extra',sorted(have-want))
        print('done k',k,'d',d,'orders',len(orders),flush=True)
