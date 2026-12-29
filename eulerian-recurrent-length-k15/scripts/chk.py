import sys
s=list(map(int,sys.stdin.read().split("FOUND:")[1].split()));N=len(s);n=max(s)+1
E=set()
for p in range(N):
    e=frozenset((s[p],s[(p+1)%N])); assert len(e)==2 and e not in E; E.add(e)
assert len(E)==n*(n-1)//2
g=min((q-p)%N for p in range(N) for q in range(N) if p!=q and s[p]==s[q])
print("n",n,"valid Euler circuit, min gap",g)
