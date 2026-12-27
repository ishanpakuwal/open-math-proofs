import random,itertools
def RG(n,E):
    m=len(E); co=[0]*(m+1)
    for mask in range(1<<m):
        succ=[[] for _ in range(n)]
        for k,(i,j) in enumerate(E):
            (succ[j].append(i) if mask>>k&1 else succ[i].append(j))
        ind=[0]*n
        for u in range(n):
            for v in succ[u]: ind[v]+=1
        st=[u for u in range(n) if ind[u]==0]; c=0
        while st:
            u=st.pop(); c+=1
            for v in succ[u]:
                ind[v]-=1
                if ind[v]==0: st.append(v)
        if c==n: co[bin(mask).count('1')]+=1
    while co[-1]==0: co.pop()
    return co
d={}
for l in open('r6.txt'):
    w,c=l.split(':'); d[w]=[int(x) for x in c.split()]
bad=0
for w in d:
    p=[int(x) for x in w]; E=[(i,j) for i in range(6) for j in range(i+1,6) if p[i]>p[j]]
    if RG(6,E)!=d[w]: bad+=1
print("n=6 all perms brute vs DP mismatches",bad)
