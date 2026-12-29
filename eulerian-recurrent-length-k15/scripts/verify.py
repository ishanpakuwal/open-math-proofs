import sys
s=list(map(int,open(sys.argv[1]).read().split('FOUND:')[1].split('\n')[0].split()))
N=len(s); n=max(s)+1; assert N==n*(n-1)//2
E=set()
for p in range(N):
    e=frozenset((s[p],s[(p+1)%N])); assert len(e)==2 and e not in E; E.add(e)
assert len(E)==N
g=min((q-p)%N for p in range(N) for q in range(N) if p!=q and s[p]==s[q])
print('n',n,'edges',N,'all edges once: True','shortest subcycle',g,'= n -',n-g)
