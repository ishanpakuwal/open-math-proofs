import random, sys
from itertools import combinations
k=int(sys.argv[1]); n=int(sys.argv[2]); N=int(sys.argv[3]); T=int(sys.argv[4]); random.seed(int(sys.argv[5]))
def sums(A,r): return len({sum(c) for c in combinations(A,r)})
def score(A): return sums(A,k+1)*(k+1)/(sums(A,k)*(n-k))
best=0
for t in range(T):
    A=sorted(random.sample(range(N),n)); s=score(A)
    for it in range(300):
        B=A[:]; B[random.randrange(n)]=random.randrange(N)
        if len(set(B))<n: continue
        B=sorted(B); s2=score(B)
        if s2>=s: A,s=B,s2
    if s>best: best=s; print(round(s,5),A,flush=True)
