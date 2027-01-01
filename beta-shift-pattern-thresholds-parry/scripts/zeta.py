import itertools,sys
def pat(w,n,L=60):
    sh=[w[i:i+L] for i in range(n)]
    if len(set(sh))<n: return None
    srt=sorted(range(n),key=lambda i:sh[i]); pi=[0]*n
    for r,i in enumerate(srt): pi[i]=r+1
    return pi
def zeta(pi):
    n=len(pi); inv=[0]*(n+1)
    for i,v in enumerate(pi): inv[v]=i+1   # 1-based positions
    seq=[inv[v] for v in range(1,n+1) if inv[v]!=n]
    z={}; bars=0
    if pi[n-1]==1 and pi[n-2]==2: bars=1
    prev=None
    for j in seq:
        if prev is not None and pi[prev]>pi[j]: bars+=1   # pi(i+1)>pi(j+1): pi is 0-based list so pi[i] = π(i+1)
        z[j]=bars; prev=j
    return [z[i] for i in range(1,n)]
def search(t,maxs=4,alph='0123'):
    m=len(t)
    for r in range(0,maxs+1):
        for s in itertools.product(alph,repeat=r):
            s=''.join(s); w=s+t+'0'*80; n=r+m+1
            pi=pat(w,n)
            if pi is None: continue
            if pi[n-1]!=1: continue
            l=pi.index(n)+1
            if l!=r+1: continue
            z=zeta(pi)
            if ''.join(map(str,z[l-1:]))==t: return s,pi
    return None
if __name__=='__main__':
    for t in sys.argv[1:]:
        print(t,search(t))
