import itertools,sys
def parts(n,mn):
    if n==1: yield []; return
    for d in range(mn,n+1):
        if n%d==0:
            for p in parts(n//d,d): yield [d]+p
for n in range(3,25):
    for mods in parts(n,2):
        els=list(itertools.product(*[range(m) for m in mods]))
        idx={e:i for i,e in enumerate(els)}
        A=[[idx[tuple((x+y)%m for x,y,m in zip(a,b,mods))] for b in els] for a in els]
        z=idx[tuple(0 for _ in mods)]
        neg=[idx[tuple((-x)%m for x,m in zip(a,mods))] for a in els]
        pairs=[];seen=set()
        for e in range(len(els)):
            if e==z or neg[e]==e or e in seen: continue
            seen|={e,neg[e]}; pairs.append(e)
        cnt=0
        for ch in itertools.product([0,1,2],repeat=len(pairs)):
            S=[p if c==1 else neg[p] for p,c in zip(pairs,ch) if c]
            if not S: continue
            Ss=set(S)
            ok=True;anyc=False
            for s in S:
                d=sum(1 for a in S if A[neg[a]][s] in Ss)   # b = s - a
                c=sum(1 for a in S if neg[A[a][s]] in Ss)  # b = -(a+s)
                if d<=c: ok=False;break
                if c: anyc=True
            if ok and anyc: print("CEX",n,mods,[els[s] for s in S]); cnt+=1; break
        print(n,mods,"done",cnt,flush=True)
