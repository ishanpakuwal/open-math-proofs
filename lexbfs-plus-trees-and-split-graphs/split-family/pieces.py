import sys
import os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
exec(open(os.path.join(HERE,'test_c2.py')).read().split('if __name__')[0])
def ie(k,i):  # index -> (top,o)
    return (False,i) if i<=k//2 else (True,k-i)
def iev(k,e): return k-e[1] if e[0] else e[1]
def parse(k,s,minrun=8):
    P=[];t=0;n=len(s)
    while t<n:
        best=None
        for per in (1,2):
            for step in (1,-1):
                # pattern: classes and shifts relative to first element index
                j=t
                while j+per<n and all(s[j+per+q]//k==s[j+q]//k and (s[j+per+q]%k - s[j+q]%k)==step for q in range(per)):
                    j+=per
                reps=(j-t)//per+1
                if reps>=minrun and (best is None or reps*per>best[0]): best=(reps*per,per,step,reps)
        if best:
            L,per,step,reps=best
            first=s[t:t+per]; last=s[t+L-per:t+L]
            base=min(v%k for v in first)
            pat=[(v//k, v%k-base) for v in first]
            j_first=base; j_last=min(v%k for v in last)
            lo,hi=(j_first,j_last) if step==1 else (j_last,j_first)
            P.append(('run',pat,ie(k,lo),ie(k,hi),step==-1)); t+=L
        else:
            v=s[t]; P.append(('tok',v//k,ie(k,v%k))); t+=1
    return P
def evalP(k,P):
    out=[]
    for p in P:
        if p[0]=='tok': out.append(p[1]*k+iev(k,p[2]))
        else:
            _,pat,lo,hi,desc=p; js=list(range(iev(k,lo),iev(k,hi)+1))
            if desc: js=js[::-1]
            for j in js:
                for cl,sh in pat: out.append(cl*k+j+sh)
    return out
if __name__=='__main__':
    K=60; n,adj,S=orders(K)
    PS=[parse(K,S[r]) for r in range(5)]
    for r in range(5): print(r,len(PS[r]),[p for p in PS[r] if p[0]=='run'])
    import pickle; pickle.dump(PS,open('PS.pkl','wb'))
    for k in range(16,90):
        n,adj,S=orders(k)
        ok=[evalP(k,PS[r])==list(S[r]) for r in range(5)]
        if not all(ok): print('mismatch',k,ok)
    print('checked 16..89')
