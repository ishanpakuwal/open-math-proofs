"""Which of the 4694 short laws are unstable for the reason used in Theorem 1?

Usage: python3 scan_short_laws.py PATH_TO_equational_theories   (needs numpy)
Uses the project's own implication table (data/2024-11-10-outcomes.json.zip) and the
implications stated in its Lean files. Takes well under a minute.

Near models: a large set with a special element 0, and x◇y given by one rule for distinct
nonzero x, y (x, y, 0, min or max), with separate rules for x◇x, 0◇x and x◇0. A law E is listed if
it holds at generic inputs of such a model while some law E' implied by E (among finite models)
fails at generic inputs without ever using a special entry. Then E' fails on a positive fraction
of inputs near the model, so no exact model can be close.
"""
import json, zipfile, re, subprocess, itertools, random, sys
import numpy as np
P=sys.argv[1].rstrip('/')+'/'
L=[l.strip() for l in open(P+'data/equations.txt')]
z=zipfile.ZipFile(P+'data/2024-11-10-outcomes.json.zip'); d=json.load(z.open(z.namelist()[0]))
assert [int(e[8:]) for e in d['equations']]==list(range(1,4695))
F=np.array([['proof_true' in s for s in r] for r in d['outcomes']],dtype=bool)
out=subprocess.run(['grep','-rhoE',r'theorem (Finite\.)?Equation[0-9]+_implies_Equation[0-9]+',P+'equational_theories'],capture_output=True,text=True).stdout
for a,b in re.findall(r'Equation(\d+)_implies_Equation(\d+)',out):
    if int(a)<=4694 and int(b)<=4694: F[int(a)-1,int(b)-1]=True
while True:
    G=(F.astype(np.float32)@F.astype(np.float32))>0
    if (G==F).all(): break
    F=G
def parse(s):
    s=s.replace(' ','');p=0
    def at():
        nonlocal p
        if s[p]=='(':
            p+=1;r=ex();assert s[p]==')';p+=1;return r
        c=s[p];p+=1;return 'xyzwuv'.index(c)
    def ex():
        nonlocal p
        a=at()
        while p<len(s) and s[p]=='◇': p+=1;a=(a,at())
        return a
    return ex()
E=[tuple(parse(t) for t in l.split('=')) for l in L]
gen={'x':lambda x,y:x,'y':lambda x,y:y,'0':lambda x,y:0,'min':min,'max':max}
one={'0':lambda x:0,'x':lambda x:x}
class M:
    def __init__(s,g,dg,l,r): s.k=(g,dg,l,r);s.g=gen[g];s.d=one[dg];s.l=one[l];s.r=one[r]
    def op(s,x,y):
        if x==0 and y==0:return 0
        if x==0: s.sp=True;return s.l(y)
        if y==0: s.sp=True;return s.r(x)
        if x==y: s.sp=True;return s.d(x)
        return s.g(x,y)
def ev(m,t,v): return v[t] if isinstance(t,int) else m.op(ev(m,t[0],v),ev(m,t[1],v))
perm=list(itertools.permutations([1,2,3,4,5]));random.seed(1);S=[list(p)+[6] for p in random.sample(perm,60)]
best=set()
for k in itertools.product(gen,one,one,one):
    m=M(*k); G=np.zeros(4694,bool);B=np.zeros(4694,bool)
    for i,(a,b) in enumerate(E):
        ok=True;rb=False
        for v in S:
            m.sp=False
            if ev(m,a,v)!=ev(m,b,v):
                ok=False
                if not m.sp: rb=True;break
        G[i]=ok;B[i]=rb
    bad=(F[G]&B).any(axis=1); ids=np.flatnonzero(G)[bad]
    for i in ids: best.add(int(i)+1)
nt=sorted(e for e in best if not F[e-1,1])
print(len(best),"unstable laws found;",len(best)-len(nt),"of them have only the one-element finite model,",len(nt),"do not:")
print(nt)
BG=[j for j in range(4694) if F[1570,j] and F[j,1570]]; m=M('min','0','x','x')
print("laws equivalent to",L[1570],":",[j+1 for j in BG],"lowest failure rate in the min example:",
      min(sum(ev(m,E[j][0],v)!=ev(m,E[j][1],v) for v in S)/len(S) for j in BG))
