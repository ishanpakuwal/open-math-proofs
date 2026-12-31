import sys; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from nul import *
def model(n,k):
    m=n+k; r=m%k; s=m%(k+1); q=m//(k+1); eps=(-1)**q
    g=lambda j: -eps if j>=s else eps
    T=lambda j: ((j-r)%k+s)%(k+1)
    # path: backwards from k: a_k=0 -> b_{(k-s)%(k+1)} ... T^{-1}
    Tinv={T(j):j for j in range(k)}
    # cycles of T on {0..k-1} excluding path
    path=[]; x=k
    while x in Tinv: x=Tinv[x]; path.append(x)
    # path values: a_k=0; a_{Tinv(k)}: a_k = g_k (lam - a_{Tinv k}) => a_prev = lam - a_k/g_k
    c=0; cur=k; cs=[]
    while cur in Tinv:
        prev=Tinv[cur]; c = 1 - c*g(cur)  # since 1/g=g
        cs.append(c); cur=prev
    # end: cur has no preimage => cur = (k - ...)? b end condition: b_k=0 relates to a_cur via type I? return c_h
    seen=set(path)|{k}; cyc=[]
    for j in range(k):
        if j in seen: continue
        C=[j]; seen.add(j); y=T(j)
        while y!=j: C.append(y); seen.add(y); y=T(y)
        cyc.append(C)
    mus=[]
    for C in cyc:
        p=1
        for j in C: p*= -g(T(j))
        mus.append(p)
    return dict(r=r,s=s,eps=eps,h=len(path),cs=cs,cyc=cyc,mu=mus)
if __name__=="__main__":
 for k in [3,5,7,9]:
    K=k*k+k; bad=0
    for n in range(1,2*K+1):
        N0=n-rank(S(n,k)); M=model(n,k)
        sym=None
        if N0==1:
            v=kerbasis(S(n,k))[0]; sym=all((v[i]-v[n-1-i])%P==0 for i in range(n))
        mu=M['mu'][0] if M['mu'] else None
        H1 = (mu==-1 and len(M['cyc'])>0 and len(M['cyc'][0])%2==1 and (len(M['cs'])==0 or True))
        if N0==1 and sym!= (mu==-1): bad+=1; print("bad",k,n,N0,sym,mu,len(M['cyc']))
    print(k,"bad",bad)
print("test kernel skew when mu=+1, and kernel sym dims")
for k in [3,5,7,9,11]:
    K=k*k+k; cnt=0; bad=0
    for n in range(1,2*K+1):
        M=model(n,k)
        if not(M['mu'] and M['mu'][0]==1): continue
        B=kerbasis(S(n,k)); cnt+=1
        for v in B:
            if not all((v[i]+v[n-1-i])%P==0 for i in range(n)): bad+=1; break
    print(k,cnt,"nonskew",bad)
