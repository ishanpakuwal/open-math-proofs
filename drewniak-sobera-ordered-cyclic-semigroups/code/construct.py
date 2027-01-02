# Explicit construction for Drewniak–Sobera Conjecture 1: for k, d, c < k and every p in
# [k-c, k-c + a(a-1)d/2 + a*b] (k-c = a*d + b), build a shift-compatible partial order on
# <a> = {a^1..a^(k+d-1)} with index k, period d, comparability index c, comparability number p.
import sys
def red(e,k,d): return e if e<k else k+(e-k)%d
def K(n,k,d): return red(n+((k-n+d-1)//d)*d,k,d) if n<k else n   # kernel element = n mod d
def build(k,d,c,x):   # x[g] for g=1..a : number of gap-g pairs
    R={(n,K(n,k,d)) for n in range(c,k)}
    for g,xg in x.items():
        f=k-g*d-xg
        for n in range(max(f,c),k-g*d): R.add((n,n+g*d))
    return R
def check(R,k,d):
    for (x,y) in R:
        a,b=red(x+1,k,d),red(y+1,k,d)
        if a!=b and (a,b) not in R: return 'shift'
        if (y,x) in R: return 'antisym'
    for (x,y) in R:
        for (u,v) in R:
            if y==u and (x,v) not in R: return 'trans'
    return None
bad=0
for k in range(2,int(sys.argv[1])+1):
  for d in range(1,int(sys.argv[2])+1):
    for c in range(1,k):
        a,b=divmod(k-c,d); M={g:k-c-g*d for g in range(1,a+1)}
        lo=k-c; hi=lo+a*(a-1)*d//2+a*b; assert hi==lo+sum(M.values())
        got=set()
        for j in range(a,0,-1):
            for y in range(0,M[j]+1):
                x={g:(M[g] if g>j else (y if g==j else 0)) for g in M}
                R=build(k,d,c,x); e=check(R,k,d)
                cc=min(n for n,_ in R)
                if e or cc!=c: bad+=1; print('FAIL',k,d,c,x,e,cc)
                got.add(len(R))
        if a==0: got.add(len(build(k,d,c,{})))
        if got!=set(range(lo,hi+1)): bad+=1; print('RANGE',k,d,c,sorted(set(range(lo,hi+1))-got))
print('failures',bad)
