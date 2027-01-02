from math import isqrt
from decimal import Decimal, getcontext
getcontext().prec=80
r2=Decimal(2).sqrt(); v=3-2*r2
def fr(j): x=j*r2; return x-int(x)
M=300
cnt=0;K=None
for j in range(1,10**6):
    if fr(j)<v: cnt+=1
    if cnt>=M+1: K=j+1;break
from sortedcontainers import SortedList
sl=SortedList(); att=set()
for k in range(1,K):
    f=fr(k); b=sl.bisect_left(f); sl.add(f)
    if f>v: att.add(b)
miss=[m for m in range(M+1) if m not in att]
print("K",K,"missing values <=",M,":",miss)
