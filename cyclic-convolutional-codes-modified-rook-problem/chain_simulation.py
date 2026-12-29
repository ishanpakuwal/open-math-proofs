import random
def run(n,trials=20000):
    worst=0
    for _ in range(trials):
        # random partial injection on n-1 points: bijection f, free point w
        f=list(range(n)); random.shuffle(f)
        w=random.randrange(n)
        h={g:f[g] for g in range(n) if g!=w}
        u=random.choice(list(h)); pnew=random.randrange(n)
        # remove u
        V={f[w],h[u]}; del h[u]
        P=[w,u]  # old, new
        delta=pnew; steps=0; old=w; new=u
        seen=set()
        while True:
            steps+=1
            ok=False
            for g in (old,new):
                if (g+delta)%n in V:
                    h[g]=(g+delta)%n; ok=True; break
            if ok: break
            g=old; val=(g+delta)%n
            z=[k for k in h if h[k]==val][0]
            d2=(h[z]-z)%n
            del h[z]; h[g]=val
            delta=d2; old,new=new,z
            st=(old,new,delta,tuple(sorted(h.items())))
            if st in seen or steps>10*n*n: print("loop",n); return None
            seen.add(st)
        worst=max(worst,steps)
    return worst
for n in range(2,14): print(n,run(n))
