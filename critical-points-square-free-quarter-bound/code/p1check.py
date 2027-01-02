import sys
def sqf(s):
    n=len(s)
    return not any(s[i:i+L]==s[i+L:i+2*L] for L in range(1,n//2+1) for i in range(n-2*L+1))
def ext_ok(s):
    n=len(s)
    return not any(s[n-L:]==s[n-2*L:n-L] for L in range(1,n//2+1))
for N in map(int,sys.argv[1:]):
    xs=['']
    for k in range(N):
        xs=[x+c for x in xs for c in '012' if ext_ok(x+c)]
    good=[x for x in xs if sqf('0'+x+'02'+x+'10'+x+'02'+x+'0')]
    print(N,len(xs),len(good),good[:2])
