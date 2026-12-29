import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lst import states, qterms, amp1
from const import Phi
import flint
def sector(L,h,c): return [s for s in states(L,h) if sum(q for _,q in s)==c]
def qmat(L,src,dst):
    idx={t:i for i,t in enumerate(dst)}
    M=flint.fmpz_mat(max(1,len(dst)),max(1,len(src)))
    for j,s in enumerate(src):
        for c,t in qterms(L,s,amp1):
            if c: M[idx[t],j]+=c
    return M
for L in range(4,13,2):
    for h in range(2,L,2):
        S5=sector(L,h+1,-1); S4=sector(L,h,0); S3=sector(L,h-1,1)
        Q5=qmat(L,S5,S4); Q4=qmat(L,S4,S3)
        r5=Q5.rank() if S5 else 0; r4=Q4.rank() if S3 else 0
        K,nk=Q4.nullspace() if S3 else (None,len(S4))
        # pairing of Phi with kernel
        ph=[Phi(s) for s in S4]
        pr=any(sum(ph[i]*K[i,k] for i in range(len(S4))) for k in range(nk)) if S3 else None
        print(L,h,'dimH',len(S4)-r4-r5,'Phi pairs with ker:',pr,flush=True)
