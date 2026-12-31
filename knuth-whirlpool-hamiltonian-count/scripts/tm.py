# Transfer-matrix count of Hamiltonian-type whirlpools (Knuth, Whirlpool permutations, problem (a)).
# Letter for a column: (sigma, g) where sigma = rows of the column in time order,
# g[0..m] gap types: 'E' empty, 'L' path is left of this column there, 'R' right of it.
import itertools, sys
from fractions import Fraction

def vortex(a,b,c,d):
    v=[a,b,c,d]; k=v.index(min(v)); w=v[k:]+v[:k]
    return (w[1]<w[2]<w[3]) or (w[3]<w[2]<w[1])

def letters(m):
    out=[]
    for sigma in itertools.permutations(range(m)):
        for g in itertools.product('ELR',repeat=m+1):
            ok=True
            for i in range(1,m):
                if g[i]=='E' and abs(sigma[i-1]-sigma[i])!=1: ok=False;break
            if not ok: continue
            # the path is one sequence: both ends can't be on the same "outside" if... (allowed)
            out.append((sigma,g))
    return out

def blocks(sigma,g,sep):
    """split column sequence at gaps of type sep. returns (lead, list of blocks (lists of rows), trail)
    lead/trail = whether g[0]/g[m] == sep"""
    m=len(sigma); bl=[[sigma[0]]]
    for i in range(1,m):
        if g[i]==sep: bl.append([sigma[i]])
        else: bl[-1].append(sigma[i])
    return g[0]==sep, bl, g[m]==sep

def compatible(A,B,m):
    sa,ga=A; sb,gb=B
    leadR,BA,trailR=blocks(sa,ga,'R')
    leadL,DB,trailL=blocks(sb,gb,'L')
    # global order alternates blocks of A (col j world) and B (col j+1 world)
    # A first iff A's lead is not R. Then B must have lead L.
    if leadR:   # something of col>=j+1 comes first -> D first; then B's lead must not be L
        if leadL: return None
        first='B'
    else:
        if not leadL: return None
        first='A'
    # trailing
    lastA = not trailR   # last world is A iff A's trail is not R
    if lastA != trailL: return None   # B's trail must be L iff last world is A
    seq=[]; ia=ib=0; cur=first
    while ia<len(BA) or ib<len(DB):
        if cur=='A':
            if ia>=len(BA): return None
            seq.append(('A',BA[ia])); ia+=1; cur='B'
        else:
            if ib>=len(DB): return None
            seq.append(('B',DB[ib])); ib+=1; cur='A'
    if seq[-1][0]!=('A' if lastA else 'B'): return None
    # junction adjacency: consecutive blocks join by a horizontal step in the same row
    for (x,bx),(y,by) in zip(seq,seq[1:]):
        if bx[-1]!=by[0]: return None
    # A's leading gap: if 'E' path starts at A's first cell, and A is first block: fine.
    # merged time order of 2m cells
    order={}
    t=0
    for w,bl in seq:
        for r in bl:
            order[(w,r)]=t; t+=1
    for i in range(m-1):
        if not vortex(order[('A',i)],order[('B',i)],order[('B',i+1)],order[('A',i+1)]): return None
    return True

def count(m,N):
    L=letters(m)
    first=[x for x in L if 'L' not in x[1]]
    last=set(x for x in L if 'R' not in x[1])
    T={}
    for A in L:
        T[A]=[B for B in L if compatible(A,B,m)]
    res=[]
    # n=1: a single column with no L, no R: Hamiltonian path of a column
    v={A:1 for A in first}
    res.append(sum(c for A,c in v.items() if A in last))
    for n in range(2,N+1):
        w={}
        for A,c in v.items():
            for B in T[A]:
                w[B]=w.get(B,0)+c
        v=w
        res.append(sum(c for A,c in v.items() if A in last))
    return res, T, first, last

if __name__=='__main__':
    m=int(sys.argv[1]); N=int(sys.argv[2])
    res,T,first,last=count(m,N)
    print(m,res)
