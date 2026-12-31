import itertools,sys
# continuous model: boundaries lam_1<..<lam_r (positive integers), weights delta>0, sum t<=c
# need C(x) == d(x)^2 mod c for all x in (0, 2*max) (check at half-integers)
def check(lams,dels,c):
    r=len(lams); P=2*lams[-1]
    for j in range(P):
        x=j+0.5
        d=sum(dl for l,dl in zip(lams,dels) if l>x)
        C=0
        for a in range(r):
            for b2 in range(r):
                if max(lams[a],lams[b2])<=x<lams[a]+lams[b2]: C+=dels[a]*dels[b2]
        if (C-d*d)%c: return False
    return True
def comps(t,r):
    for cut in itertools.combinations(range(1,t),r-1):
        yield [b-a for a,b in zip((0,)+cut,cut+(t,))]
for c in map(int,sys.argv[1].split(',')):
    P=int(sys.argv[2]); found=0
    for r in range(1,5):
        for lams in itertools.combinations(range(1,P+1),r):
            for t in range(r,c+1):
                for dels in comps(t,r):
                    if not check(list(lams),dels,c): continue
                    # runs: (lam_{k-1}, lam_k) digit u_k=sum dels[k-1:]
                    prev=0
                    for k in range(r):
                        u=sum(dels[k:])
                        if (u*u)%c and lams[k]>prev:
                            found+=1
                            if found<=5: print("c",c,"lams",lams,"dels",dels,"bad run",(prev,lams[k]),"u",u)
                        prev=lams[k]
    print("c",c,"P",P,"bad configs",found)
