import sys
src=open(__import__("os").path.join(__import__("os").path.dirname(__file__),"check_zeta.py")).read().split("Dn=hseqs")[0].replace("m=int(sys.argv[1]); n=int(sys.argv[2])","")
exec(src)
def steps_from_h(h,n):
    # u_k = x-coordinate of k-th north step = #{j : h_j < k}
    return tuple(sum(1 for x in h if x<k) for k in range(1,n+1))
def covers(u,m):
    n=len(u); res=[]
    for i in range(1,n):  # 0-based i corresponds to position i+1 in {2..n}
        if u[i-1]<u[i]:
            k=i
            while k+1<n and u[k+1]-u[i] < m*(k+1-i): k+=1
            v=list(u)
            for j in range(i,k+1): v[j]-=1
            res.append(tuple(v))
    return res
for (m,n) in [(1,4),(1,5),(2,3),(2,4),(3,4),(2,5)]:
    D=hseqs(m*n,lambda j:-(-j//m),n)
    U={steps_from_h(h,n):h for h in D}
    br={h:bracket(word(h,n,m)) for h in D}
    # closure
    import itertools
    succ={u:covers(u,m) for u in U}
    for u in U:
        for v in succ[u]: assert v in U,(u,v)
    up={}
    order=sorted(U,key=lambda u:-sum(u))  # covers decrease sum
    for u in sorted(U,key=lambda u:sum(u)):
        pass
    # compute reachability by DFS
    reach={}
    def R(u):
        if u in reach: return reach[u]
        s={u}
        for v in succ[u]: s|=R(v)
        reach[u]=s; return s
    bad=0
    for u in U:
        Ru=R(u)
        for v in U:
            a = v in Ru
            b = all(x<=y for x,y in zip(br[U[u]],br[U[v]]))
            if a!=b: bad+=1
    print(m,n,len(U),"mismatch rotation-closure vs bracket order:",bad)
