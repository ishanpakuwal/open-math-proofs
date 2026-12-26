# Brute-force check of Q4758 using the paper's literal definition of pattern containment.
import functools, itertools, sys
# tree: None or (L,R)
@functools.lru_cache(None)
def trees(n):
    if n==0: return [None]
    out=[]
    for i in range(n):
        for L in trees(i):
            for R in trees(n-1-i): out.append((L,R))
    return out
def nodes(T):
    # return list of nodes as dicts with ids: build arrays
    L=[];R=[];
    def rec(t):
        if t is None: return -1
        k=len(L); L.append(-1); R.append(-1)
        l=rec(t[0]); r=rec(t[1]); L[k]=l; R[k]=r; return k
    rec(T); return L,R
def desc(L,R,v):
    if v<0: return set()
    s={v}; st=[v]
    while st:
        u=st.pop()
        for w in (L[u],R[u]):
            if w>=0: s.add(w); st.append(w)
    return s
# pattern 31245: root r, left child a (=1), a's right child b (=2), r's right child c (=4), c's right child d(=5)
# pattern edges: list of (child, parent, side, e)
def contains(T, e):  # e = dict for a,b,c,d in {0,1}
    L,R=nodes(T); n=len(L)
    D={v:desc(L,R,v) for v in range(n)}
    def ok(par,ch,side,contig):
        if contig: return (L if side=='L' else R)[par]==ch
        sub=(L if side=='L' else R)[par]
        return ch in D[sub] if sub>=0 else False
    for r in range(n):
        for a in range(n):
            if not ok(r,a,'L',e['a']): continue
            for b in range(n):
                if not ok(a,b,'R',e['b']): continue
                for c in range(n):
                    if not ok(r,c,'R',e['c']): continue
                    for d in range(n):
                        if ok(c,d,'R',e['d']) and len({r,a,b,c,d})==5: return True
    return False
NM=int(sys.argv[1]) if len(sys.argv)>1 else 9
for eb in (0,1):
  for ed in (0,1):
    A={'a':0,'b':eb,'c':1,'d':ed}; B={'a':1,'b':eb,'c':0,'d':ed}
    ca=[sum(not contains(T,A) for T in trees(n)) for n in range(1,NM+1)]
    cb=[sum(not contains(T,B) for T in trees(n)) for n in range(1,NM+1)]
    print('e(b)=%d e(d)=%d'%(eb,ed),'0-1-:',ca,' 1-0-:',cb, ca==cb, flush=True)

# Recursion from the proof, and comparison with the paper's Table 3 and OEIS A176677.
def rec(N):
    a=[1]
    for n in range(1,N+1):
        nu=lambda j: 1 if j==0 else a[j-1]
        a.append(sum(a[i]*a[n-1-i]-(a[i]-1)*(a[n-1-i]-nu(n-1-i)) for i in range(n)))
    return a
a=rec(30)
table3=[1,2,5,14,41,123,375,1158,3615,11393,36209,115940]   # paper, Table 3, n=1..12
print('recursion n=1..12 equals the paper\'s table:', a[1:13]==table3)
A176677=[1,1,1,2,5,14,41,123,375,1158,3615,11393,36209,115940,373709,1211740,3949969,12937612,42558745,140547051,465799527,1548766044,5164917003,17271369744,57900615135,194558333460,655168354935,2210681734671]  # OEIS data
print('recursion equals A176677 shifted (a_n = A176677(n+1)), n=0..26:', a[:27]==A176677[1:28])
print('a_n for n=0..20:', a[:21])
