import numpy as np, math, sys
from pydivsufsort import divsufsort, kasai
from phi import run, block, r1
LIM=int(sys.argv[1]); ms=[int(x) for x in sys.argv[2:]]
a=[1]
for m in ms: a+=block(m)
M=['0','0'*(a[0]-1)+'1']
for k in range(1,len(a)): 
    M.append(M[k]*a[k]+M[k-1])
    if len(M[-1])>LIM: break
x='1'
for k in range(0,len(M)):
    x+=M[k]
    if len(x)>LIM: break
x=x[:LIM]; n=len(x)
arr=np.frombuffer(x.encode(),dtype=np.uint8)-48
P=np.concatenate([[0],np.cumsum(arr)])
bal=all((lambda s:(s.max()-s.min())<=1)(P[L:]-P[:-L]) for L in [2,3,5,8,13,21,55,144,377,1000,4181,10946,50000])
print('len',n,'balanced on tested lengths',bal)
sa=np.asarray(divsufsort(x)); lcp=np.asarray(kasai(x,sa))  # lcp[i] between sa[i], sa[i+1]
order=np.argsort(-lcp[:-1],kind='stable')
parent=list(range(n)); m1=[int(p) for p in sa]; m2=[n+10]*n
def find(u):
    while parent[u]!=u:
        parent[u]=parent[parent[u]]; u=parent[u]
    return u
G=np.zeros(int(lcp.max())+2,dtype=np.int64)
best=n+10; idx=0; L=len(order)
for t in range(int(lcp.max()),0,-1):
    while idx<L and lcp[order[idx]]>=t:
        r=int(order[idx]); u=find(r); v=find(r+1)
        vals=sorted([m1[u],m2[u],m1[v],m2[v]])
        parent[v]=u; m1[u],m2[u]=vals[0],vals[1]
        if vals[1]<best: best=vals[1]
        idx+=1
    G[t]=best
# r(t,x) = t + G[t]  (0-indexed second occurrence start)
ratio={t:(t+G[t])/t for t in range(1,len(G)) if G[t]<n}
# compare with formula: rep per q_k range
q=[0,1]
for aa in a: q.append(aa*q[-1]+q[-2])
v=run(a,K=1)
for (k,A,B,mn) in v:
    qk,qk1,qkm=q[k+1],q[k+2],q[k]
    lo,hi=qk+qkm-1, qk1+qk-2
    if hi+5>=len(G) or G[hi]>=n: break
    dmin=min(ratio[t] for t in range(lo,hi+1) if t in ratio)
    print(k,'a_k',a[k-1],'formula min(A,B)=%.6f'%mn,'direct min r/n on [%d,%d]=%.6f'%(lo,hi,dmin))
print('--- exact W check')
W=1  # |W_1|
Wl={1:1}
for k in range(1,len(a)): Wl[k+1]=Wl[k]+q[k]   # |W_{k+1}|=|W_k|+q_{k-1}; q_{k-1}=q[k]
for k in range(2,len(a)):
    qk,qkm=q[k+1],q[k]
    t=Wl[k]/qk; e=qkm/qk
    nA=Wl[k]+qk+qkm-2; nB=qk+qkm-2
    if nA+2>=len(G) or G[nA]>=n: break
    A=1+(1+e)/(t+1+e); B=1+(t+e)/(1+e)
    rA=(nA+G[nA])/nA; rB=(nB+G[nB])/nB
    # also true local min over the two ranges of lower bound
    lo1,hi1=qk+qkm-1, Wl[k]+qk+qkm-2
    lo2,hi2=Wl[k]+qk+qkm-1, q[k+2]+qk-2
    m1_=min((t_+G[t_])/t_ for t_ in range(lo1,hi1+1)) if hi1<len(G) and G[hi1]<n else None
    print(k,'A=%.6f r(nA)/nA=%.6f  B=%.6f r(nB)/nB=%.6f  min on [qk+qk-1-1, nA]=%s'%(A,rA,B,rB, '%.6f'%m1_ if m1_ else '-'))
