# check the injection (E,F) -> (E',F') directly, on the derivative model, all u of length m, all t
import sys
def indsets(S):
    S=sorted(S);res=[]
    def rec(i,cur,last):
        res.append(frozenset(cur))
        for k in range(i,len(S)):
            if last is None or S[k]>last+1:
                cur.append(S[k]);rec(k+1,cur,S[k]);cur.pop()
    rec(0,[],None);return res
def move(u,E,m):
    u=set(u)
    for j in E:
        u^={j}
        if j+1<=m: u^={j+1}
    return frozenset(u)
def indep(A): return all(a+1 not in A for a in A)
m=int(sys.argv[1]); cnt=0
for bits in range(1<<m):
    S=frozenset(i+1 for i in range(m) if bits>>i&1)
    seen={}
    for E in indsets(S):
        for F in indsets(move(S,E,m)):
            E2=set(E);F2=set(F)
            for j in E:
                if j+1 not in S and j<m and j+1 in F:
                    if not (j-1 in F and j-1 in S): F2.discard(j+1);F2.add(j)
                    else: E2.discard(j);E2.add(j-1);F2.discard(j+1)
            E2=frozenset(E2);F2=frozenset(F2)
            assert E2<=S and F2<=S and indep(E2) and indep(F2) and len(E2)==len(E) and len(F2)<=len(F),(S,E,F)
            key=(E2,F2); assert key not in seen,(S,E,F,seen.get(key)); seen[key]=(E,F); cnt+=1
print("injection ok, m",m,"pairs",cnt)
