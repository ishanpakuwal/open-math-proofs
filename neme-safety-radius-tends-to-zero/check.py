import itertools, random
from fractions import Fraction as Fr
# binary tree as nested tuples; NEME score = sum over internal nodes of avg cross D / 2
def leaves(t): return [t] if not isinstance(t,tuple) else leaves(t[0])+leaves(t[1])
def score(t,D):
    if not isinstance(t,tuple): return 0
    A,B=leaves(t[0]),leaves(t[1])
    return sum(D[x][y] for x in A for y in B)/Fr(2*len(A)*len(B))+score(t[0],D)+score(t[1],D)
def cat(ls):  # caterpillar
    t=ls[0]
    for x in ls[1:]: t=(t,x)
    return t
def ultra(t,h,heights):
    pass
a,b=10,10; mu=Fr(1)
A=list(range(a)); B=list(range(a,a+b)); c=a+b; n=a+b+1
# heights: A caterpillar internal heights 1..a-1, B same; v1 at h1 = max(a,b); root h2 = h1+1
TA=cat(A); TB=cat(B)
def dist_cat(ls,x,y):
    i,j=ls.index(x),ls.index(y); return 2*max(i,j)  # lca height = max index (heights 1..)
h1=max(a,b); h2=h1+1
D=[[Fr(0)]*n for _ in range(n)]
for x in range(n):
    for y in range(n):
        if x==y: continue
        if x in A and y in A: d=dist_cat(A,x,y)
        elif x in B and y in B: d=dist_cat(B,x,y)
        elif c in (x,y): d=2*h2
        else: d=2*h1
        D[x][y]=Fr(d)
T=((TA,TB),c); Tp=(TA,(TB,c))
print('exact: sigma(T)',score(T,D),'sigma(T\')',score(Tp,D),'diff',score(Tp,D)-score(T,D),'pred',mu/(b+1))
delta=Fr(2)*(a+b)/(a*(b+1))*mu*Fr(101,100)
E=[r[:] for r in D]
for x in B: E[x][c]-=delta; E[c][x]-=delta
print('delta/mu',float(delta),'sigma(T)',float(score(T,E)),'sigma(T\')',float(score(Tp,E)), score(Tp,E)<score(T,E))
