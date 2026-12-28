import sys
def rounds(u1,u2,n):
    S1=set(range(n));S2=set(range(n));r=0
    while True:
        def reg1(i): return max(max(u1[k][j] for k in S1)-u1[i][j] for j in S2)
        def reg2(j): return max(max(u2[i][k] for k in S2)-u2[i][j] for i in S1)
        m1=min(reg1(i) for i in S1); m2=min(reg2(j) for j in S2)
        N1={i for i in S1 if reg1(i)==m1}; N2={j for j in S2 if reg2(j)==m2}
        if N1==S1 and N2==S2: return r
        S1,S2=N1,N2; r+=1
for k in range(1,12):
    n=k+1; L=lambda t:k+1-t
    u1=[[0]*n for _ in range(n)]; u2=[[0]*n for _ in range(n)]
    for t in range(1,n):
        u1[t][t]=L(t); u1[t][0]=-L(t); u2[0][t]=-L(t)
        if t>=2: u2[t-1][t]=L(t)
    print(n, rounds(u1,u2,n), 2*n-2)
