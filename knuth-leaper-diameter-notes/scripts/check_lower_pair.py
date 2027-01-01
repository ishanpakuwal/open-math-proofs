from collections import deque
from math import gcd
bad=0;cnt=0
for r in range(1,8):
  for s in range(r+1,60):
    if gcd(r+s,2*r)!=1: continue
    m,n=r+s,2*s
    def nb(x,y):
      for dx,dy in ((r,s),(s,r)):
        for a in (dx,-dx):
          for b in (dy,-dy):
            X,Y=x+a,y+b
            if 0<=X<m and 0<=Y<n: yield X,Y
    P=(0,2*s-1); Q=(0,(s+r-1)%(2*r))
    d={P:0};dq=deque([P])
    while dq:
      u=dq.popleft()
      for v in nb(*u):
        if v not in d: d[v]=d[u]+1; dq.append(v)
    tau=(s-r)%(2*r); T=tau if tau<=r else 2*r-tau
    D=d[Q]; cnt+=1
    if (2*r+T)*s > r*D+2*r*r+2*r: bad+=1; print("BAD",r,s,D)
print(cnt,"cases, bad",bad)
