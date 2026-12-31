import itertools,sys
alive=[0,1,3,4,5,6,7,8,9,10,12,13]; mp={v:i for i,v in enumerate(alive)}
K=[0,1,3,4,5,6]; nb={7:0x22,8:0x9,9:0x32,10:0xf,12:0x58,13:0x50}
E=set()
for a,b in itertools.combinations(K,2): E.add((mp[a],mp[b]))
for v,x in nb.items():
    for j in K:
        if x>>j&1: E.add((mp[j],mp[v]))
E=sorted(E); n=12
print('edges',len(E),E)
adj={v:set() for v in range(n)}
for a,b in E: adj[a].add(b); adj[b].add(a)
def lexplus(sig):
    pos={v:i for i,v in enumerate(sig)}
    lab={v:() for v in range(n)}; out=[]; rem=set(range(n))
    for step in range(n):
        b=max(rem,key=lambda v:(lab[v],pos[v]))
        out.append(b); rem.remove(b)
        for w in adj[b]:
            if w in rem: lab[w]=lab[w]+(n-step,)
    return tuple(out)
s=tuple(int(x) for x in "3 2 10 11 7 5 0 8 1 9 4 6".split())
seq=[s]
for i in range(30): seq.append(lexplus(seq[-1]))
for i in range(len(seq)):
    js=[j for j in range(i) if seq[j]==seq[i]]
    if js: print('first repeat sigma',i,'= sigma',js[0],'period',i-js[0]); break
for i,x in enumerate(seq[:10]): print(i,''.join('abcdefghijkl'[v] for v in x), x)
