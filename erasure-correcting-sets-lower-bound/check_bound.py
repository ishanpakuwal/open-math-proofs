# Exhaustive check at r=4 of the statements used in the proof (no SAT):
# (a) Lemma 0: A not generic  <=>  some k has span(Y_k ∪ {k}) = V  (checked against Prop 3.2 directly)
# (b) every B with |B| >= 5*2^(r-3) has a good k; true threshold 2^(r-1)+1.
import itertools
r=4; N=16
def rank(vs):
    basis=[]
    for v in vs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
def good_exists(B):
    Bs=set(B)
    return any(rank([y for y in Bs if (y^k) in Bs]+[k])==r for k in range(1,N))
# all r x (r-1) full-rank matrices, as tuples of row vectors (ints < 2^(r-1))
mats=[M for M in itertools.product(range(2**(r-1)),repeat=r) if rank(list(M))==r-1]
def apply(a,M):
    v=0
    for i in range(r):
        if a>>i&1: v^=M[i]
    return v
def generic(A):
    return all(any(bin(apply(a,M)).count('1')==1 for a in A) for M in mats)
cnt=0
for size in range(5,9):
    for A in itertools.combinations(range(1,N),size):
        B=[x for x in range(1,N) if x not in A]
        g=generic(A); e=good_exists(B)
        assert g == (not e), (A,)
        cnt+=1
print("Lemma 0 agrees with Prop 3.2 on",cnt,"sets A of size 5..8 at r=4")
for m in range(8,16):
    allgood=all(good_exists(B) for B in itertools.combinations(range(1,N),m))
    print("|B| =",m,"every B has a good k:",allgood)
