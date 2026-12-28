import sys
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'check_minimum.py')).read()
exec(src.split("seen={}")[0])
FULL=(1<<n)-1
def bits(S): return [i for i in range(n) if S>>i&1]
def pc(S): return bin(S).count('1')
def children(t,S):
    kids=[c for c in set(t)|{1<<i for i in range(n)} if c!=S and c&S==c]
    return [c for c in kids if not any(d!=c and d&c==c for d in kids)]
def construction(t):
    F=[]
    for c in t:
        if c!=FULL and 2<=pc(c)<=n-2:
            F+=[c, FULL^c]
    F=list(dict.fromkeys(F))
    Ta,Tb=children(t,FULL)
    if pc(Ta)<pc(Tb): Ta,Tb=Tb,Ta
    if pc(Tb)==1:
        ch=children(t,Ta)
        cand=[u for u in bits(Ta) if (1<<u) not in ch]
        u,v=cand[0],cand[1]
        R=[Ta^(1<<u), Ta^(1<<v)]
    else:
        a1,a2=children(t,Ta); b1,b2=children(t,Tb)
        R=[a1|b1, a2|b2]
    return F, R
ok=True; maxlen=0
idx={t:i for i,t in enumerate(T_all)}
for i,t in enumerate(T_all):
    F,R=construction(t)
    G=F+R
    assert len(F)==2*(n-3), (len(F))
    mask=0
    for s in G: mask|=1<<s
    sig=Ps[i]&mask
    cnt=sum(1 for Q in Ps if Q&mask==sig)
    maxlen=max(maxlen,len(G))
    if cnt!=1: ok=False; print('FAIL',i,cnt); break
print('n',n,'all trees determined:',ok,'size',maxlen,'= 2n-4' if maxlen==2*n-4 else '')
