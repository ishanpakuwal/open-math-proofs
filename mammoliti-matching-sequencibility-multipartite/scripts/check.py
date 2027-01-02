# check a starter F0 (list of edges, inf vertices as ('i',a)) for K_s(n): sequence F0+t, t=0..d-1 cyclic; windows of m=N/2-1
import sys
def check(s,n,F0,cyc=True):
    d=(s-1)*n; N=s*n; m=N//2-1
    def sh(v,t): return v if isinstance(v,tuple) else (v+t)%d
    seq=[(sh(a,t),sh(b,t)) for t in range(d) for (a,b) in F0]
    # edge set check
    def part(v): return ('P',) if isinstance(v,tuple) else v%(s-1)
    es=set()
    for a,b in seq:
        if part(a)==part(b): return 'intra-part edge'
        es.add(frozenset((a,b)))
    if len(es)!=len(seq) or len(seq)!=s*(s-1)*n*n//2: return 'not a decomposition %d %d'%(len(es),len(seq))
    L=len(seq)
    for i in range(L):
        for j in range(1,m):
            if i+j>=L and not cyc: break
            e=seq[i]; f=seq[(i+j)%L]
            if set(e)&set(f): return 'window fail at %d,%d'%(i,j)
    return 'ok'
def starter_n2(s):
    d=2*s-2; t=(s-2)//2
    F=[(('i',0),0)]+[((-j)%d,j) for j in range(1,t+1)]+[(('i',1),t+1)]
    lo,hi=t+2,d-t-1
    while lo<hi: F.append((lo,hi)); lo+=1; hi-=1
    return F
if __name__=='__main__':
    for s in range(3,26):
        print(s, check(s,2,starter_n2(s)))

def starter_gen(s,n,variant):
    d=(s-1)*n; sp=d//2+1
    base=starter_n2(sp)
    F=[];tail=[];k=2
    for (a,b) in base:
        if isinstance(a,tuple): F.append((('i',0 if a[1]==0 else 1),b)); continue
        diff=min((a-b)%d,(b-a)%d)
        if diff%(s-1)==0:
            if variant==1: F+= [(('i',k),a),(('i',k+1),b)]
            elif variant==2: F.append((('i',k),a)); tail.append((('i',k+1),b))
            elif variant==3: F.append((('i',k),b)); tail.append((('i',k+1),a))
            elif variant==4: tail=[(('i',k+1),b)]+tail; F.append((('i',k),a))
            k+=2
        else: F.append((a,b))
    return F+tail

def starter_s3(n):
    d=2*n
    return [(('i',a),a) for a in range(n)]+[(n+j,2*n-1-j) for j in range(n//2)]

def Sset(s,n):
    d=(s-1)*n; S=set()
    for D in range(1,d):
        j,i=divmod(D,s-1)
        if i==0: continue
        if s%2==0: inS = (i%2==1)
        else: inS = (i%2==1) if j<n//2 else ((s-1-i)%2==0)
        if inS: S.add(D)
    return S
def starter_gen2(s,n):
    d=(s-1)*n; S=Sset(s,n); r=-1; l=0; F=[]; a=0
    while r+l<d-1:
        r+=1
        if r+l+1 in S: l+=1; F.append((r%d,(-l)%d))
        else: F.append((('i',a),r%d)); a+=1
    return F
def sanity_S(s,n):
    d=(s-1)*n; S=Sset(s,n)
    ok=all((D in S)!=((d-D) in S) for D in range(1,d) if D%(s-1))
    ok&=all(D%(s-1) for D in S) and all(D+1 not in S for D in S)
    return ok
