import math,sys
from collections import deque
from sympy.utilities.iterables import partitions
n=int(sys.argv[1]); N=math.factorial(n)//2
cls={}
for p in partitions(n):
    p=dict(p)
    z=1
    for k,m in p.items(): z*=k**m*math.factorial(m)
    if sum((k-1)*m for k,m in p.items())%2: continue
    split=all(m==1 and k%2==1 for k,m in p.items())
    size=N//z if split else N//(z//2)
    lab=''.join(f"{k}^{m}" if m>1 else f"{k}" for k,m in sorted(p.items(),reverse=True))
    cls.setdefault(size,[]).append(lab+("(split)" if split else ""))
V=sorted(s for s in cls if s>1)
for s in V: print(s,cls[s])
adj={a:[b for b in V if b!=a and (a%b==0 or b%a==0)] for a in V}
def bfs(s):
    d={s:0};q=deque([s])
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y not in d: d[y]=d[x]+1;q.append(y)
    return d
best=(0,)
for s in V:
    d=bfs(s)
    for t,v in d.items():
        if v>best[0]: best=(v,s,t)
print("diameter",best)
# path
s,t=best[1],best[2]; d=bfs(s); path=[t]
while path[-1]!=s:
    x=path[-1]; path.append([y for y in adj[x] if d.get(y,99)==d[x]-1][0])
print("path",path[::-1])
