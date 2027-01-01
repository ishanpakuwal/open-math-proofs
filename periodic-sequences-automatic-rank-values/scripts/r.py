import sys
def partitions(n):
    # restricted growth strings
    a=[0]*n
    def rec(i,m):
        if i==n: yield tuple(a); return
        for v in range(m+2):
            a[i]=v; yield from rec(i+1,max(m,v))
    a[0]=0
    yield from rec(1,0)
def minper(s):
    l=len(s)
    for p in range(1,l+1):
        if l%p==0 and all(s[i]==s[(i+p)%l] for i in range(l)): return p
def rank(s,k):
    l=len(s); seen=set(); seqs=set(); st=[(1%l,0)]
    while st:
        c,r=st.pop()
        if (c,r) in seen: continue
        seen.add((c,r)); seqs.add(tuple(s[(c*n+r)%l] for n in range(l)))
        for d in range(k): st.append(((c*k)%l,(r+d*c)%l))
    return len(seqs)
k=int(sys.argv[1])
for l in range(2,int(sys.argv[2])+1):
    R=set()
    for s in partitions(l):
        if minper(s)==l: R.add(rank(s,k))
    print(l,sorted(R))
