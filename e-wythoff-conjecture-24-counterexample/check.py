import sys
N=int(sys.argv[1])
G=[[0]*N for _ in range(N)]
for s in range(2*N):
  for a in range(max(0,s-N+1),min(s,N-1)+1):
    b=s-a
    if b>=N: continue
    S=set()
    for k in range(1,a+1): S.add(G[a-k][b])
    for k in range(1,b+1): S.add(G[a][b-k])
    # remove i>=1 from one pile, j<=i from the other, j>=1 (both orientations)
    sm=min(a,b)
    for i in range(1,sm+1):
      for j in range(1,i+1):
        if a<=b: S.add(G[a-i][b-j])
        if b<=a: S.add(G[a-j][b-i])
    g=0
    while g in S: g+=1
    G[a][b]=g
for a in range(9,-1,-1): print(a,G[a][:10])
bad=[]
for a in range(N):
  for r in range(0,a//2+1):
    if a+r<N:
      exp=3 if (a==2 and r==0) else 2*a+r
      if G[a][a+r]!=exp: bad.append((a,r,G[a][a+r]))
print('conj23 bad',bad[:10],len(bad))
bad=[]
for a in range(4,N):
  for r in range(2,a+2):
    if 3*a+r<N and G[a][3*a+r]!=4*a+r-1: bad.append((a,r,G[a][3*a+r]))
print('conj24 bad',bad[:10],len(bad))
