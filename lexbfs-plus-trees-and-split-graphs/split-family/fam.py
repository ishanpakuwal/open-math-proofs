import random, sys
def graph(k, X=(0,3,5), Y=(0,1,3,5,6)):
    n=3*k; adj=[set() for _ in range(n)]
    for i in range(k):
        for j in range(k):
            if i!=j: adj[i].add(j)
    for i in range(k):
        for a in X: u=(i+a)%k; adj[k+i].add(u); adj[u].add(k+i)
        for a in Y: u=(i+a)%k; adj[2*k+i].add(u); adj[u].add(2*k+i)
    return n,adj
def lexplus(n,adj,sig):
    pos=[0]*n
    for i,v in enumerate(sig): pos[v]=i
    lab=[0]*n; rem=set(range(n)); out=[]
    for st in range(n):
        b=max(rem,key=lambda v:(lab[v],pos[v])); out.append(b); rem.remove(b)
        for w in adj[b]:
            if w in rem: lab[w]|=1<<(n-st)
    return tuple(out)
def name(k,v):
    return ('K%d'%v) if v<k else ('X%d'%(v-k)) if v<2*k else ('Y%d'%(v-2*k))
def rot(k,sig,c):
    return tuple(((v%k+c)%k)+ (v//k)*k for v in sig)
def find(k,tries=200,seed=1):
    n,adj=graph(k); rng=random.Random(seed)
    for _ in range(tries):
        s=list(range(n)); rng.shuffle(s); s=tuple(s); seen={s:0}; seq=[s]
        while True:
            s=lexplus(n,adj,s); 
            if s in seen: break
            seen[s]=len(seq); seq.append(s)
        j=seen[s]; per=len(seq)-j
        if per==4*k: return n,adj,seq[j:]
    return None
if __name__=='__main__':
    k=int(sys.argv[1]); r=find(k)
    n,adj,cyc=r
    # find a 4-step block where sweep4 = rot +1 or -1
    for st in range(4):
        a=cyc[st]; b=cyc[st+4]
        for c in range(k):
            if rot(k,a,c)==b: print('start',st,'shift',c)
    # print 4 consecutive orders, normalised so that sigma_1's first vertex index is 0
    s0=cyc[0]
    for t in range(5):
        print(t,' '.join(name(k,v) for v in cyc[t]))
