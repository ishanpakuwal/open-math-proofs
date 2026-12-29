# Step 3: integral twisted weights h<=0 are impossible (uses the functions of check.py)
import check as _c
from check import *
U=[0]
for J in range(1,31):
    q,_=pole({-J:1},J); U.append(sum(c*cI(i,1) for i,c in q.items()))
cost=lambda J: sum(d for d in range(1,J+1,2) if J%d==0)
for k in (2,3,4,5,6,7,8):
    p,c0=pole({-k+i:vac[i] for i in range(k)},k); f0=sum(c*cT(i,1) for i,c in p.items()); b=(vac[k]-c0)//24; D=extremal(k,1)[0]
    out=[]
    for J in range(2*k,31,2):   # h=k-J/2<=0
        ch=range(J,0,-2); c=sum(map(cost,ch)); u=f0+sum(U[j] for j in ch)
        out.append((str(Fr(2*k-J,2)),c,'cost' if c>b else ('trace>D' if u>D else 'ALLOWED')))
    print(k,'budget',b,'D',D,out)
