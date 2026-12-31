import itertools
from collections import deque
exec(open('b.py').read().split('def analyze')[0])
def typeA(n):
    S=[]
    for i in range(n):
        p=list(range(n+1)); p[i],p[i+1]=p[i+1],p[i]; S.append(tuple(p))
    return S
def typeB(n):
    S=[]
    p=list(range(2*n)); p[0],p[n]=p[n],p[0]; S.append(tuple(p))
    for i in range(n-1):
        p=list(range(2*n)); p[i],p[i+1]=p[i+1],p[i]; p[n+i],p[n+i+1]=p[n+i+1],p[n+i]; S.append(tuple(p))
    return S
class Case:
    def __init__(s,S,i0,gnames):
        s.S=S; s.i0=i0; W=gen_group(S); s.W=W; e=tuple(range(len(S[0]))); s.e=e
        s0=S[i0]; R=[mul(s0,x) for j,x in enumerate(S) if j!=i0]
        s.G=R+[inv(r) for r in R]; s.gn=gnames  # names for G entries
        L={e:0}; wd={e:[]}; dq=deque([e])
        while dq:
            x=dq.popleft()
            for gi,g in enumerate(s.G):
                y=mul(g,x)
                if y not in L: L[y]=L[x]+1; wd[y]=[gi]+wd[x]; dq.append(y)
        s.L=L; s.wd=wd; s.Wp=sorted(L,key=lambda w:(L[w],wd[w]))
        # palindromes by closure: gens and a x a
        pw={}
        for gi,g in enumerate(s.G):
            if g not in pw: pw[g]=('single',gi)
        ch=True
        while ch:
            ch=False
            for x in list(pw):
                for gi,g in enumerate(s.G):
                    y=mul(mul(g,x),g)
                    if y not in pw: pw[y]=('cons',gi,x); ch=True
        s.pw=pw; s.P=list(pw)
        That={mul(mul(w,x),inv(w)) for w in W for j,x in enumerate(S) if j!=i0}
        assert set(s.P)=={mul(t,s0) for t in That}
    def name(s,w): 
        k=s.Wp.index(w); return 'w%d'%k
    def palword(s,p):
        t=s.pw[p]
        if t[0]=='single': return [t[1]]
        return [t[1]]+s.palword(t[2])+[t[1]]
    def palproof(s,p):
        t=s.pw[p]
        if t[0]=='single': return 'IsPal.single %s'%s.gn[t[1]]
        a=s.gn[t[1]]; inner=s.palword(t[2])
        return '(IsPal.cons %s [%s] (%s))'%(a,', '.join(s.gn[i] for i in inner),s.palproof(t[2]))
    def lean_elems(s):
        out=[]
        for k,w in enumerate(s.Wp):
            word=s.wd[w]
            expr=' * '.join(s.gn[i] for i in word) if word else '1'
            out.append('def w%d : G := %s'%(k,expr))
        out.append('def Wp : List G := [%s]'%', '.join('w%d'%k for k in range(len(s.Wp))))
        out.append('def tbl : List (G × ℕ) := [%s]'%', '.join('(w%d, %d)'%(k,s.L[w]) for k,w in enumerate(s.Wp)))
        out.append('def ell (w : G) : ℕ := ((tbl.find? (fun q => decide (q.1 = w))).map Prod.snd).getD 0')
        out.append('def Pl : List G := [%s]'%', '.join(s.name(p) for p in s.P))
        return '\n'.join(out)
