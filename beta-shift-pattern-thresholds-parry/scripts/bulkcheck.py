# check zeta==digits and the structural conditions for many Parry words (finite greedy t and infinite u p^inf), construction with L = len(a)+2
import itertools,sys
from construct import build
D=int(sys.argv[1]); M=int(sys.argv[2])
def adm_fin(t):
    w=t+'0'*80; return all(w[k:k+60]<w[:60] for k in range(1,len(t)))
def adm_inf(u,p):
    w=(u+p*100)[:200]; return all(w[k:k+120]<w[:120] for k in range(1,len(u)+len(p)+1)) and not (set(p)=={str(max(map(int,u+p)))})
bad=[];cnt=0
for m in range(1,M+1):
  for t in itertools.product(map(str,range(D+1)),repeat=m):
    t=''.join(t)
    if t[0]=='0': continue
    if t[-1]!='0' and adm_fin(t):
        cnt+=1; x,w,n,pi,z,ok=build(t,'')
        if not(ok and pi[n-1]==1 and pi.index(n)==len(x) and pi[n-2]!=2): bad.append(t)
    for s in range(1,m):
        u,p=t[:s],t[s:]
        if set(p)=={'0'}: continue
        # minimal representation: skip if p is a power or u ends with last letter of p (non-minimal)
        if any(len(p)%d==0 and p==p[:d]*(len(p)//d) for d in range(1,len(p))): continue
        if u and u[-1]==p[-1]: continue
        if not adm_inf(u,p): continue
        cnt+=1; x,w,n,pi,z,ok=build(u,p)
        c=pi[n-1]; l=pi.index(n)+1; k=pi.index(c-1)+1 if c>1 else -1
        ends=all(pi[n-c+i]==i+1 for i in range(c))
        if not(ok and l==len(x)+1 and k==l+len(u) and not ends): bad.append((u,p,ok,l,k,ends))
print(cnt,'words; bad:',bad[:10],len(bad))
