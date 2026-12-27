import itertools,random,sys
def covers(B,T): return len(T-B)==1
def ok(F,n,m,Ts):
    return all(any(covers(B,T) for B in F) for T in Ts)
def test(n,m,trials,seed):
    random.seed(seed)
    Ts=[frozenset(c) for t in range(1,m+1) for c in itertools.combinations(range(n),t)]
    allB=[frozenset(c) for s in range(0,m) for c in itertools.combinations(range(n),s)]
    bad=0
    for _ in range(trials):
        # random family biased to small sets, then make covering, then minimal
        F=random.sample(allB,random.randint(3,len(allB)//3))
        F=list(set(F))
        while not ok(F,n,m,Ts):
            F.append(random.choice(allB)); F=list(set(F))
        if random.random()<0.5:
            random.shuffle(F)
            for B in list(F):
                G=[C for C in F if C!=B]
                if ok(G,n,m,Ts): F=G
        for B in F:
            if len(B)<=m-2:
                G=[C for C in F if C!=B]
                if not any(ok(G+[B|{y}],n,m,Ts) for y in range(n) if y not in B):
                    bad+=1
                    print('no single swap',n,m,sorted(map(sorted,F)),'B',sorted(B)); return
    print(n,m,'all swaps fine',trials)
for a in sys.argv[1:]:
    n,m=map(int,a.split(',')); test(n,m,2000,2)
