import itertools,sys
def cyc_count(perm):
    n=len(perm); seen=[0]*n; c=0
    for i in range(n):
        if not seen[i]:
            c+=1; j=i
            while not seen[j]: seen[j]=1; j=perm[j]
    return c
def genus(P,n):
    pi=[0]*n
    for b in P:
        b=sorted(b)
        for t in range(len(b)): pi[b[t]]=b[(t+1)%len(b)]
    inv=[0]*n
    for i in range(n): inv[pi[i]]=i
    comp=[inv[(i+1)%n] for i in range(n)]
    return (n+1-len(P)-cyc_count(comp))//2
for g in range(2,6):
    n=2*g+3
    # candidate: A = {0,2,4,...,2g} minus..., try simple pattern families
    found=[]
    for labels in itertools.product(range(3),repeat=n):
        if labels[0]!=0: continue
        if len(set(labels))<3: continue
        # canonical: first occurrences order 0,1,2
        firsts=[labels.index(c) for c in range(3)]
        if firsts!=sorted(firsts): continue
        P=[[i for i in range(n) if labels[i]==c] for c in range(3)]
        if min(len(b) for b in P)<2: continue
        if genus(P,n)==g: found.append(''.join('abc'[x] for x in labels))
        if len(found)>=6: break
    print(g,n,found)
